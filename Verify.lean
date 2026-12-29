import AncientSphere

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `AncientSphere`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "AncientSphere.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `AncientSphere
  for path in (← System.FilePath.walkDir "AncientSphere") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`AncientSphere).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

/-- Guard the published proof route. These results must be used transitively
by the proof of Theorem 1.2 itself. -/
private def steps : List Name := [
  `AncientSphere.polar_exists_unique,
  `AncientSphere.DefinedAt.local_angle,
  `AncientSphere.MeridianGraph.principal,
  `AncientSphere.Embedded.charts,
  `AncientSphere.OuterGeometry.noCap,
  `AncientSphere.Nested.lemma_5_2_i,
  `AncientSphere.Stereo.projection,
  `AncientSphere.EuclideanLift.blaschke,
  `AncientSphere.Stereo.pullback_ball,
  `AncientSphere.Nested.lemma_5_2_ii,
  `AncientSphere.Nested.corollary_5_3,
  `AncientSphere.theorem_5_1,
  `AncientSphere.Nested.theorem_5_4,
  `AncientSphere.Graph.polar_second_form,
  `AncientSphere.OuterGeometry.polar_pde,
  `AncientSphere.lemma_6_3_small,
  `AncientSphere.StarAbout.cap_barriers,
  `AncientSphere.proposition_6_4,
  `AncientSphere.Graph.eq_6_2,
  `AncientSphere.Graph.mixed_contact_order,
  `AncientSphere.Graph.eq_6_3,
  `AncientSphere.Graph.height_mean_value,
  `AncientSphere.Graph.compare,
  `AncientSphere.Flow.lemma_6_5,
  `AncientSphere.reflection_symmetry]

/- The comparison must actually use the ordinary mean value theorem. -/
run_cmd do
  let env ← getEnv
  let some ci := env.find? `AncientSphere.Graph.height_mean_value
    | throwError "Missing the mean value estimate"
  let some term := ci.value? true | throwError "Missing proof"
  unless term.getUsedConstants.contains `exists_deriv_eq_slope do
    throwError "The estimate in (6.4) must use the mean value theorem."

/-- Check each dependency in the proof where the paper uses it. -/
private def routes : List (Name × List Name) := [
  (`AncientSphere.theorem_1_2, steps),
  (`AncientSphere.theorem_1_2_coordinates, [
    `AncientSphere.PrincipalCoordinates.tangents,
    `AncientSphere.boundedPast_iff_limsup,
    `AncientSphere.theorem_1_2]),
  (`AncientSphere.Nested.lemma_5_2_i, [
    `AncientSphere.Stereo.projection,
    `AncientSphere.EuclideanLift.blaschke,
    `AncientSphere.Stereo.pullback_ball,
    `AncientSphere.single_contact,
    `AncientSphere.Stereo.strict_convexity,
    `AncientSphere.Stereo.projected_curve]),
  (`AncientSphere.Flow.backward, [
    `AncientSphere.Nested.corollary_5_3,
    `AncientSphere.Nested.boundary_limit,
    `AncientSphere.Nested.lemma_5_2_i,
    `AncientSphere.theorem_5_1,
    `AncientSphere.OuterGeometry.noCap]),
  (`AncientSphere.Flow.lemma_6_5, [
    `AncientSphere.StarAbout.cap_barriers,
    `AncientSphere.proposition_6_4,
    `AncientSphere.Graph.eq_6_2,
    `AncientSphere.Graph.eq_6_3,
    `AncientSphere.Graph.height_mean_value,
    `AncientSphere.Graph.weighted_maximum,
    `AncientSphere.Pinching.derivative_at_maximum,
    `AncientSphere.Graph.eq_6_2_full,
    `AncientSphere.Graph.eq_6_4,
    `AncientSphere.Graph.height_cylinder,
    `AncientSphere.HeightGraph.height_cutoff,
    `AncientSphere.Speed.spectral_derivative]),
  (`AncientSphere.Harnack.proposition_3_4, [
    `AncientSphere.Harnack.Ancient.shifted_weak,
    `AncientSphere.Harnack.Ancient.harnack,
    `AncientSphere.Harnack.Ancient.mean_bound,
    `AncientSphere.Harnack.Ancient.shifted]),
  (`AncientSphere.theorem_4_1, [
    `AncientSphere.Variation.eq_2_1,
    `AncientSphere.Variation.eq_2_2,
    `AncientSphere.Pinching.first_pinching,
    `AncientSphere.Pinching.reverse_pinching,
    `AncientSphere.Pinching.umbilic]),
  (`AncientSphere.remark_4_3, [
    `AncientSphere.Strict.ScalarEquation.positive,
    `AncientSphere.Strict.remark_4_3,
    `AncientSphere.theorem_4_1]),
  (`AncientSphere.theorem_4_4, [
    `AncientSphere.Curve.Material.density_evolution,
    `AncientSphere.Curve.Material.curvature_evolution,
    `AncientSphere.Curve.Flow.q_antitone,
    `AncientSphere.Curve.Flow.total_limit,
    `AncientSphere.Curve.Polar.isoperimetric,
    `AncientSphere.Curve.Flow.q_eq,
    `AncientSphere.Curve.Flow.isoperimetric_equality]),
  (`AncientSphere.Examples.example_7_1_full, [
    `AncientSphere.Examples.oval_limit,
    `AncientSphere.Examples.antipodal_blowup]),
  (`AncientSphere.Examples.example_7_2_full, [
    `AncientSphere.Examples.ellipse_limit,
    `AncientSphere.Examples.ellipse_equator]),
  (`AncientSphere.theorem_4_1_family, [
    `AncientSphere.Pinching.first_pinching,
    `AncientSphere.Pinching.reverse_pinching,
    `AncientSphere.Pinching.umbilic,
    `AncientSphere.Variation.SpectralData.convex,
    `AncientSphere.contracting_spheres]),
  (`AncientSphere.remark_4_3_spectral, [
    `AncientSphere.Strict.ScalarEquation.positive,
    `AncientSphere.Strict.remark_4_3_spectral]),
  (`AncientSphere.theorem_4_4_motion, [
    `AncientSphere.Curve.Flow.q_antitone,
    `AncientSphere.Curve.Flow.total_limit,
    `AncientSphere.Curve.Polar.isoperimetric,
    `AncientSphere.Curve.Flow.q_eq,
    `AncientSphere.Curve.Flow.isoperimetric_equality,
    `AncientSphere.Curve.Material.pole_eq]),
  (`AncientSphere.Nested.rolling_radius, [
    `AncientSphere.Nested.lemma_5_2_i,
    `AncientSphere.Stereo.projection,
    `AncientSphere.EuclideanLift.blaschke,
    `AncientSphere.Stereo.pullback_ball,
    `AncientSphere.single_contact]),
  (`AncientSphere.theorem_1_2_journal, [
    `AncientSphere.Assumption_1_1.differential_nonneg,
    `AncientSphere.Assumption_1_1.monotone,
    `AncientSphere.theorem_1_2_coordinates,
    `AncientSphere.Flow.backward,
    `AncientSphere.Flow.backward_c1,
    `AncientSphere.Flow.lemma_6_5,
    `AncientSphere.EuclideanLift.blaschke,
    `AncientSphere.reflection_symmetry,
    `AncientSphere.Stereo.strict_convexity,
    `AncientSphere.Graph.eq_6_2_full]),
  (`AncientSphere.lemma_3_1_i, [
    `AncientSphere.Round.Speed.power_evolution,
    `AncientSphere.Round.Speed.curvature_deriv,
    `AncientSphere.Round.Speed.integrated_power,
    `AncientSphere.Round.Speed.sublinear_power]),
  (`AncientSphere.lemma_3_1_ii, [
    `AncientSphere.Round.Speed.cos_radius,
    `AncientSphere.Round.Speed.one_homogeneous]),
  (`AncientSphere.OuterGeometry.lemma_3_2, [
    `AncientSphere.OuterGeometry.open_hemisphere,
    `AncientSphere.Round.Speed.mem_times,
    `AncientSphere.Round.Speed.lifetime_le,
    `AncientSphere.Round.Speed.outer_compare,
    `AncientSphere.Round.first_contact]),
  (`AncientSphere.theorem_4_1_original_time, [
    `AncientSphere.TimeChange.normalized,
    `AncientSphere.TimeChange.jet,
    `AncientSphere.theorem_4_1_family]),
  (`AncientSphere.remark_4_3_family, [
    `AncientSphere.TraceExtension.on_cone,
    `AncientSphere.TraceExtension.formula,
    `AncientSphere.Strict.ScalarEquation.positive,
    `AncientSphere.theorem_4_1_family]),
  (`AncientSphere.lemma_5_2_i, [
    `AncientSphere.Embedded.uniform_past,
    `AncientSphere.Nested.rolling_radius,
    `AncientSphere.Stereo.projection,
    `AncientSphere.EuclideanLift.blaschke,
    `AncientSphere.Stereo.pullback_ball,
    `AncientSphere.single_contact]),
  (`AncientSphere.lemma_5_2_ii_and_corollary_5_3, [
    `AncientSphere.Embedded.uniform_past,
    `AncientSphere.Nested.lemma_5_2_ii,
    `AncientSphere.Nested.corollary_5_3]),
  (`AncientSphere.theorem_5_4, [
    `AncientSphere.Flow.backward,
    `AncientSphere.Nested.corollary_5_3,
    `AncientSphere.Nested.lemma_5_2_i,
    `AncientSphere.theorem_5_1,
    `AncientSphere.OuterGeometry.noCap,
    `AncientSphere.limit_radius]),
  (`AncientSphere.Flow.backward_c1, [
    `AncientSphere.Nested.corollary_5_3,
    `AncientSphere.limit_radius]),
  (`AncientSphere.proposition_6_4_uniform, [
    `AncientSphere.lemma_6_3_ii,
    `AncientSphere.StarAbout.cap_barriers,
    `AncientSphere.arc_lipschitz,
    `AncientSphere.proposition_6_4]),
  (`AncientSphere.Flow.lemma_6_5_above, [
    `AncientSphere.Flow.lemma_6_5,
    `AncientSphere.Reflects.one_sided,
    `AncientSphere.meridian_order]),
  (`AncientSphere.Graph.eq_6_3, [
    `AncientSphere.Graph.Solution.spatial_jet,
    `AncientSphere.Graph.Solution.eigenvalues,
    `AncientSphere.Graph.Solution.power_sum,
    `AncientSphere.Graph.heightOperator_diff,
    `AncientSphere.Graph.symmetric_trace,
    `AncientSphere.Speed.spectral_derivative,
    `AncientSphere.Graph.height_deriv_le,
    `AncientSphere.Graph.Solution.cylinder_bounds,
    `AncientSphere.Graph.Solution.cylinder_strict,
    `AncientSphere.Graph.mixed_compact,
    `AncientSphere.Graph.eq_6_2_full]),
  (`AncientSphere.theorem_1_2_smooth, [
    `AncientSphere.Bundle.LocalChart.principal_data,
    `AncientSphere.Bundle.LocalChart.frame_exists,
    `AncientSphere.Bundle.continuous_curvatures,
    `AncientSphere.Bundle.Frame.crossing,
    `AncientSphere.Bundle.definedAt_of_charts,
    `AncientSphere.ConvexSlice.body,
    `AncientSphere.ConvexSlice.covers,
    `AncientSphere.PrincipalCoordinates.curvature_nonneg,
    `AncientSphere.theorem_1_2_journal,
    `AncientSphere.EuclideanLift.blaschke,
    `AncientSphere.Graph.eq_6_4,
    `AncientSphere.Graph.eq_6_3,
    `AncientSphere.Graph.height_mean_value,
    `AncientSphere.Graph.weighted_maximum,
    `AncientSphere.HeightGraph.height_cutoff]),
  (`AncientSphere.theorem_4_1_smooth, [
    `AncientSphere.SmoothConvex.family,
    `AncientSphere.ClassicalSolution.connected,
    `AncientSphere.Bundle.LocalChart.patches,
    `AncientSphere.Bundle.Cover.extremum,
    `AncientSphere.Bundle.Cover.jet,
    `AncientSphere.spectral_extension,
    `AncientSphere.theorem_4_1_original_time,
    `AncientSphere.Assumption_1_1.increasing]),
  (`AncientSphere.theorem_4_4_embedded, [
    `AncientSphere.Curve.Shortening.chart,
    `AncientSphere.Curve.one_turn,
    `AncientSphere.Curve.curve_interior,
    `AncientSphere.theorem_4_4_motion]),
  (`AncientSphere.Harnack.StrictImmersion.proposition_3_4, [
    `AncientSphere.Harnack.StrictImmersion.frame,
    `AncientSphere.Harnack.SphereFlow.proposition_3_4,
    `AncientSphere.Harnack.SphereFlow.ancient,
    `AncientSphere.Harnack.Ancient.harnack]),
  (`AncientSphere.remark_4_3_smooth, [
    `AncientSphere.Bundle.Family.scaled,
    `AncientSphere.Bundle.Family.chart,
    `AncientSphere.Bundle.Cover.jet,
    `AncientSphere.TraceExtension.on_cone,
    `AncientSphere.Strict.ScalarEquation.positive,
    `AncientSphere.remark_4_3_family]),
  (`AncientSphere.theorem_4_4_smooth, [
    `AncientSphere.Curve.SmoothShortening.support,
    `AncientSphere.Curve.tangent_curves,
    `AncientSphere.theorem_4_4_embedded,
    `AncientSphere.Curve.Flow.q_antitone,
    `AncientSphere.Curve.Polar.isoperimetric]),
  (`AncientSphere.Harnack.StrictImmersion.classify, [
    `AncientSphere.Harnack.StrictImmersion.pastLimsup_lt_top,
    `AncientSphere.Harnack.SphereFlow.proposition_3_4,
    `AncientSphere.Bundle.definedAt_of_charts,
    `AncientSphere.theorem_1_2_convex]),
  (`AncientSphere.Graph.eq_6_3_Q, [
    `AncientSphere.Graph.eq_6_3,
    `AncientSphere.Graph.HeightControl.differentiable]),
  (`AncientSphere.Harnack.StrictImmersion.classify_of_strictMono, [
    `AncientSphere.Harnack.StrictImmersion.classify,
    `AncientSphere.Assumption_1_1.partial_pos]),
  (`AncientSphere.lemma_3_2_smooth, [
    `AncientSphere.ConvexFamilyOn.geometry,
    `AncientSphere.Bundle.LocalChart.principal_data,
    `AncientSphere.PrincipalCoordinates.curvature_nonneg,
    `AncientSphere.TangentMap.outerGeometry,
    `AncientSphere.OuterGeometry.lemma_3_2,
    `AncientSphere.Round.Speed.outer_compare]),
  (`AncientSphere.theorem_5_4_smooth, [
    `AncientSphere.SmoothConvex.convexSolution,
    `AncientSphere.ConvexSolution.classical,
    `AncientSphere.theorem_5_4,
    `AncientSphere.EuclideanLift.blaschke]),
  (`AncientSphere.lemma_5_2_i_smooth, [
    `AncientSphere.SmoothConvex.convexSolution,
    `AncientSphere.ConvexSolution.classical,
    `AncientSphere.lemma_5_2_i,
    `AncientSphere.EuclideanLift.blaschke]),
  (`AncientSphere.lemma_5_2_ii_and_corollary_5_3_smooth, [
    `AncientSphere.SmoothConvex.convexSolution,
    `AncientSphere.ConvexSolution.classical,
    `AncientSphere.lemma_5_2_ii_and_corollary_5_3]),
  (`AncientSphere.remark_4_3_strict, [
    `AncientSphere.Strict.flat_equator,
    `AncientSphere.Bundle.Family.strict_normalized,
    `AncientSphere.Strict.ScalarEquation.positive,
    `AncientSphere.TraceExtension.on_cone,
    `AncientSphere.Variation.SpectralJet.at_zero]),
  (`AncientSphere.proposition_3_4_smooth, [
    `AncientSphere.Assumption_1_1.partial_pos,
    `AncientSphere.Harnack.StrictImmersion.proposition_3_4,
    `AncientSphere.Harnack.StrictImmersion.frame,
    `AncientSphere.Harnack.Ancient.harnack])]

run_cmd do
  let env ← getEnv
  for (result, required) in routes do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    for step in required do
      unless used.contains step do logError m!"{result} does not use {step}"
      if used.contains step then logInfo m!"{result} uses {step}"
