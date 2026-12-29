module

public import AncientSphere.MainTheorem
public import AncientSphere.ConvexBoundary
public import AncientSphere.ChartDefining
public import AncientSphere.PrincipalData

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real AncientSphere.Bundle
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {P N : ℝ → Y → E} {K : ℝ → Set E}
  {F : (Fin n → ℝ) → ℝ}

/-- A smooth convex embedding in the unit sphere, in material coordinates.
The normal points inwards. No principal frame or curvature data are given. -/
structure SmoothConvex (F : (Fin n → ℝ) → ℝ) (K : ℝ → Set E) (P N : ℝ → Y → E) : Prop where
  dimension : Module.finrank ℝ E = n+2
  slices : ∀ t ∈ Round.times (diag F), ConvexSlice (K t) (P t) (N t)
  injective : ∀ t ∈ Round.times (diag F), Function.Injective (P t)
  charts : ∀ y, Nonempty (LocalChart (Round.times (diag F)) P N y n)

namespace SmoothConvex
variable [FiniteDimensional ℝ E] [NeZero n] (f : SmoothConvex F K P N)

include f in
theorem principal : ∃ k : ℝ → Y → Fin n → ℝ,
    PrincipalCoordinates (Round.times (diag F)) P N k ∧
    (∀ t ∈ Round.times (diag F), ∀ x, Monotone (k t x)) ∧
    ContinuousOn (Function.uncurry k) (Round.times (diag F) ×ˢ univ) := by
  exact LocalChart.principal_data f.dimension (Round.times_open _) f.charts
    (fun t ht i => ((f.slices t ht).point i).2) (fun t ht => (f.slices t ht).unit)
    (fun t ht => (f.slices t ht).tangent)

/-- Principal curvatures obtained by diagonalizing the Weingarten map. -/
def κ := f.principal.choose

/-- Equation (1.1) with inward unit normal. -/
def moves : Prop := ∀ t ∈ Round.times (diag F), ∀ z,
  HasDerivAt (fun s => P s z) (F (f.κ t z) • N t z) t

theorem convexSolution [CompactSpace Y] (hm : f.moves) :
    ConvexSolution F K P N f.κ := by
  obtain ⟨hc,hn,ht⟩ := material_continuity (Round.times_open _) f.charts
  have hd := definedAt_of_charts f.dimension (Round.times_open _) f.charts
    (fun t ht i => ((f.slices t ht).point i).2) (fun t ht => (f.slices t ht).unit)
    (fun t ht => (f.slices t ht).tangent) f.injective
  obtain ⟨hp,ho,hk⟩ := f.principal.choose_spec
  exact ⟨hc,hn,ht,f.slices,f.injective,hd,ho,hk,hp,hm⟩

end SmoothConvex

/-- Theorem 1.2 for smooth convex embeddings. Both the velocity and the
backward bound are evaluated on the curvatures of the given embedding. -/
theorem theorem_1_2_smooth [FiniteDimensional ℝ E] [NeZero n] [CompactSpace Y] [Nonempty Y]
    (hF : Assumption_1_1 F) (f : SmoothConvex F K P N) (hm : f.moves)
    (hH : pastLimsup F f.κ < ⊤)
    (reg : (∀ t ∈ Round.times (diag F), ∀ z i, 0 < f.κ t z i) ∨ ContDiffOn ℝ 1 F (Ici 0)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ t ∈ Round.times (diag F),
      ∃ r ∈ Ioc (0:ℝ) (π/2), range (P t) = geodesicSphere e r :=
  theorem_1_2_journal f.dimension hF (f.convexSolution hm).classical hH reg

end AncientSphere
