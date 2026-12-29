import AncientSphere.Harnack
import HarnackFlows.Geometry.QuadricSurface

/-!
# Proposition 3.4 for one ancient immersion in the unit sphere

The outward unit normal and the position take values in the same Euclidean
space. A principal frame is needed only pointwise. We translate the time
variable, identify both fundamental forms in the unit sphere, and apply the
space form estimate on each translated interval.
-/

open Bundle CovariantDerivative FiberBundle Filter Function Set Topology VectorField
open TauCeti TauCeti.Manifold HarnackFlows
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace AncientSphere.Harnack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ}

/-- A smooth, strictly convex ancient solution of (1.1) in the unit sphere.
The principal curvatures κ are defined by the Weingarten equation. -/
structure SphereFlow (F : PrincipalSpeed n) where
  dimension : Module.finrank ℝ E = n
  ambient : Module.finrank ℝ V = n + 2
  X : M × ℝ → V
  ν : M × ℝ → V
  κ : M × ℝ → Fin n → ℝ
  smooth : ∀ q : M × ℝ, q.2 < 0 → ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,V) ∞ X q
  normal_smooth : ∀ q : M × ℝ, q.2 < 0 → ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,V) ∞ ν q
  position : ∀ q : M × ℝ, q.2 < 0 → ‖X q‖ = 1
  unit : ∀ q : M × ℝ, q.2 < 0 → ‖ν q‖ = 1
  orthogonal : ∀ q : M × ℝ, q.2 < 0 → ⟪ν q,X q⟫ = 0
  normal : ∀ q : M × ℝ, q.2 < 0 → ∀ v : TangentSpace I q.1,
    ⟪QuadricMotion.spatial I X q v,ν q⟫ = 0
  strict : ∀ q : M × ℝ, q.2 < 0 → κ q ∈ posCone n
  principal : ∀ q : M × ℝ, q.2 < 0 → ∃ e : Module.Basis (Fin n) ℝ (TangentSpace I q.1),
    (∀ i j, ⟪QuadricMotion.spatial I X q (e i),QuadricMotion.spatial I X q (e j)⟫ =
      if i = j then 1 else 0) ∧
    ∀ i, QuadricMotion.spatial I ν q (e i) = κ q i • QuadricMotion.spatial I X q (e i)
  equation : ∀ q : M × ℝ, q.2 < 0 →
    mvfderiv (I.prod 𝓘(ℝ)) X q (dtField I q) = (-F.Φ (κ q)) • ν q

namespace SphereFlow

variable {I M V} {F : PrincipalSpeed n} (D : SphereFlow I M V F)
  {q : M × ℝ} {s : ℝ}

def speed (y : M) (t : ℝ) : ℝ := F.Φ (D.κ (y,t))

def mean (y : M) (t : ℝ) : ℝ := ∑ i, D.κ (y,t) i

def frame (q : M × ℝ) (hq : q.2 < 0) : Module.Basis (Fin n) ℝ (TangentSpace I q.1) :=
  (D.principal q hq).choose

/-- In a principal orthonormal frame the inverse second fundamental form is
diagonal with entries 1/κᵢ. -/
def gradientTerm (y : M) (t : ℝ) : ℝ :=
  if ht : t < 0 then
    ∑ i, (mvfderiv I (fun z => D.speed z t) y (D.frame (y,t) ht i)) ^ 2 / D.κ (y,t) i
  else 0

section
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ V]

/-- Smoothness of the speed follows from the normal velocity even at
a repeated principal curvature. -/
theorem speed_smooth (hq : q.2 < 0) :
    ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ => D.speed p.1 p.2) q := by
  let v := fun p => mvfderiv (I.prod 𝓘(ℝ)) D.X p (dtField I p)
  have hv : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,V) ∞ v q :=
    ((D.smooth q hq).contMDiffAt_mvfderiv_apply (p := TotalSpace.mk' (E × ℝ) q (dtField I q))
      (m := ∞) (by simp)).comp q (contMDiff_dtField I q)
  have hh := ((innerSL ℝ (E := V)).contDiff.contMDiff.contMDiffAt.comp q hv).clm_apply
    (D.normal_smooth q hq)
  refine hh.neg.congr_of_eventuallyEq ?_
  have h : ∀ᶠ p : M × ℝ in 𝓝 q, p.2 < 0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (show q.2 ∈ Iio (0:ℝ) from hq))
  filter_upwards [h] with p hp
  change F.Φ (D.κ p) = -⟪v p,D.ν p⟫
  rw [show v p = _ from D.equation p hp,real_inner_smul_left,real_inner_self_eq_norm_sq,
    D.unit _ hp]
  ring

omit [IsManifold I ∞ M] in
theorem convex (hq : q.2 < 0) (v : TangentSpace I q.1) (hv : v ≠ 0) :
    0 < ⟪QuadricMotion.spatial I D.ν q v,QuadricMotion.spatial I D.X q v⟫ := by
  obtain ⟨e,ho,hw⟩ := D.principal q hq
  let P := QuadricMotion.spatial I D.X q
  let Z := QuadricMotion.spatial I D.ν q
  have hc (i : Fin n) : ⟪P (e i),P v⟫ = e.repr v i := by
    conv_lhs => rhs; rw [← e.sum_repr v]
    rw [map_sum,inner_sum]
    simp [P,real_inner_smul_right,ho]
  have hid : ⟪Z v,P v⟫ = ∑ i, D.κ q i * (e.repr v i)^2 := by
    conv_lhs => lhs; rw [← e.sum_repr v]
    rw [map_sum,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Z (e i) = _ := hw i
    rw [map_smul,hi,real_inner_smul_left,real_inner_smul_left]
    change e.repr v i * (D.κ q i * ⟪P (e i),P v⟫) = _
    rw [hc]
    ring
  change 0 < ⟪Z v,P v⟫
  rw [hid]
  have hn : ∃ i, e.repr v i ≠ 0 := by
    by_contra! h
    exact hv (e.repr.injective (by ext i; simp [h]))
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_pos' (fun j _ => mul_nonneg (D.strict q hq j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (D.strict q hq i) (sq_pos_of_ne_zero hi)⟩

end

section
omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ V]

/-- At time r after the starting time s the original time is s+r. -/
def shift (s : ℝ) : M × ℝ → M × ℝ := Prod.map id (fun r => s+r)

omit [TopologicalSpace M] in
theorem shift_neg (hq : q.2 ∈ Ioo 0 (-s)) : (shift s q).2 < 0 := by
  change s + q.2 < 0
  linarith [hq.2]

theorem shift_smooth (I : ModelWithCorners ℝ E H) (s : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (shift (M := M) s) := by
  have hc : ContDiff ℝ ∞ (fun t => s+t) := contDiff_const.add contDiff_id
  exact contMDiff_fst.prodMk (hc.contMDiff.comp contMDiff_snd)

theorem shift_deriv (I : ModelWithCorners ℝ E H) (s : ℝ) (q : M × ℝ)
    (v : TangentSpace I q.1) (r : ℝ) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (shift s) q (v,r) = (v,r) := by
  have hd : HasDerivAt (fun t : ℝ => s+t) 1 q.2 := (hasDerivAt_id q.2).const_add s
  have hm := hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt
  rw [shift, mfderiv_prodMap mdifferentiableAt_id hm.mdifferentiableAt,
    mfderiv_id, hm.mfderiv]
  exact Prod.ext rfl (show r • (1 : ℝ) = r by simp)

theorem shift_apply {P : M × ℝ → V}
    (hp : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,V) ∞ P (shift s q))
    (v : TangentSpace I q.1) (r : ℝ) :
    mvfderiv (I.prod 𝓘(ℝ)) (P ∘ shift s) q (v,r) =
      mvfderiv (I.prod 𝓘(ℝ)) P (shift s q) (v,r) := by
  have hd := (shift_smooth I s q).mdifferentiableAt (by simp)
  erw [mvfderiv_comp_apply q (hp.mdifferentiableAt (by simp)) hd,shift_deriv]
  rfl

theorem shift_spatial {P : M × ℝ → V}
    (hp : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ,V) ∞ P (shift s q))
    (v : TangentSpace I q.1) :
    QuadricMotion.spatial I (P ∘ shift s) q v =
      QuadricMotion.spatial I P (shift s q) v := shift_apply hp v 0

end

/-- Restrict one immersion to (s,0), translating the time origin to s. -/
def interval (hs : s < 0) : QuadricMotion I M (FlatForm.euclidean V) where
  T := -s
  hT := neg_pos.mpr hs
  dim := by rw [D.ambient,D.dimension]
  σ := 1
  τ := 1
  hσ := one_pow _
  hτ := one_pow _
  X := D.X ∘ shift s
  Z := D.ν ∘ shift s
  f := fun y r => D.speed y (s+r)
  hX := fun z hz => (D.smooth _ (shift_neg hz)).comp z (shift_smooth I s z)
  hZ := fun z hz => (D.normal_smooth _ (shift_neg hz)).comp z (shift_smooth I s z)
  hf := fun z hz => (D.speed_smooth (shift_neg hz)).comp z (shift_smooth I s z)
  nonzero := fun y r hr => (F.pos _ (D.strict (shift s (y,r)) (shift_neg hr))).ne'
  position := by
    intro z hz
    change ⟪D.X (shift s z),D.X (shift s z)⟫ = 1
    rw [real_inner_self_eq_norm_sq,D.position _ (shift_neg hz),one_pow]
  unit := by
    intro z hz
    change ⟪D.ν (shift s z),D.ν (shift s z)⟫ = 1
    rw [real_inner_self_eq_norm_sq,D.unit _ (shift_neg hz),one_pow]
  orthogonal := fun _ hz => D.orthogonal _ (shift_neg hz)
  normal := by
    intro z hz v
    rw [shift_apply (D.smooth _ (shift_neg hz))]
    exact D.normal _ (shift_neg hz) v
  spacelike := by
    intro z hz v hv
    rw [shift_apply (D.smooth _ (shift_neg hz))]
    apply real_inner_self_pos.mpr
    intro h
    have hh := D.convex (q := shift s z) (shift_neg hz) v hv
    change QuadricMotion.spatial I D.X (shift s z) v = 0 at h
    rw [h,inner_zero_right] at hh
    exact (lt_irrefl _ hh)
  convex := by
    intro z hz v hv
    rw [shift_apply (D.normal_smooth _ (shift_neg hz)),shift_apply (D.smooth _ (shift_neg hz))]
    exact D.convex (shift_neg hz) v hv

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  [IN.Boundaryless] {g : ContMDiffNondegenerateMetric (I := IN) (M := N)}
  (Q : Quadric (FlatForm.euclidean V) 1 g)
  (hd : Module.finrank ℝ EN = Module.finrank ℝ E + 1)

abbrev surface (hs : s < 0) : Hypersurface I M g := (D.interval hs).surface Q hd

section
omit [T2Space M] [BoundarylessManifold I M]

theorem surface_moves (hs : s < 0) :
    (D.surface Q hd hs).FlowsBy (fun y r => D.speed y (s+r)) := by
  apply QuadricMotion.surface_flows
  intro z hz
  change mvfderiv (I.prod 𝓘(ℝ)) (D.X ∘ shift s) z (0,(1:ℝ)) =
    (-(1:ℝ) * D.speed z.1 (s+z.2)) • D.ν (shift s z)
  erw [shift_apply (D.smooth _ (shift_neg (s := s) (q := z) hz)) 0 1,neg_one_mul]
  exact D.equation _ (shift_neg hz)

theorem surface_frame (hs : s < 0) (hq : q.2 ∈ Ioo 0 (-s)) :
    let e := D.frame (shift s q) (shift_neg hq)
    (∀ i j, (D.surface Q hd hs).first q (e i) (e j) = if i = j then 1 else 0) ∧
    ∀ i, (D.surface Q hd hs).W q (e i) = D.κ (shift s q) i • e i := by
  let e := D.frame (shift s q) (shift_neg hq)
  obtain ⟨ho,hw⟩ := (D.principal (shift s q) (shift_neg hq)).choose_spec
  have hx (v : TangentSpace I q.1) :
      (D.interval hs).dX q v = QuadricMotion.spatial I D.X (shift s q) v :=
    shift_spatial (D.smooth _ (shift_neg hq)) v
  have hν (v : TangentSpace I q.1) :
      (D.interval hs).dZ q v = QuadricMotion.spatial I D.ν (shift s q) v :=
    shift_spatial (D.normal_smooth _ (shift_neg hq)) v
  constructor
  · intro i j
    erw [surface, (D.interval hs).surface_first Q hd (q := q) hq,hx,hx]
    exact ho i j
  · intro i
    apply QuadricMotion.surface_principal _ _ _ hq
    erw [hν,hx]
    exact hw i

/-- The velocity equation agrees in all principal frames, also when the
Weingarten operator has repeated eigenvalues. -/
theorem principal_flow (hs : s < 0) :
    (D.surface Q hd hs).PrincipalFlow F 1 (fun _ => 1) (fun _ => 0) (weight g) := by
  refine ⟨D.dimension,one_ne_zero,fun _ _ => contDiffAt_const,fun _ _ => one_pos,?_⟩
  intro z hz e k hk _ hw
  change z.2 ∈ Ioo 0 (-s) at hz
  let b := D.frame (shift s z) (shift_neg hz)
  have he : F.Φ (D.κ (shift s z)) = F.Φ k := by
    rw [← F.op_eq (D.strict _ (shift_neg hz)),← F.op_eq hk,
      ← F.op.spectral_value ((D.surface Q hd hs).W z) e b _ (D.surface_frame Q hd hs hz).2,
      F.op.spectral_value _ _ e k hw]
  have hv := D.surface_moves Q hd hs z hz
  change (D.surface Q hd hs).velocity z =
    (-(D.surface Q hd hs).σ * F.Φ (D.κ (shift s z))) • (D.surface Q hd hs).ν z at hv
  rw [he] at hv
  simpa [weight,realSgn] using hv

end

omit [BoundarylessManifold I M] [IN.Boundaryless] in
private theorem gradient_principal {S : Hypersurface I M g} {r : ℝ} {y : M}
    (hr : r ∈ Ioo 0 S.T) (e : Module.Basis (Fin n) ℝ (TangentSpace I y))
    {κ : Fin n → ℝ} (hk : κ ∈ posCone n)
    (ho : ∀ i j, S.first (y,r) (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, S.W (y,r) (e i) = κ i • e i) :
    S.gradientTerm y r = ∑ i, (mvfderiv I (fun z => S.f z r) y (e i)) ^ 2 / κ i := by
  let v := S.V y r
  let q := (y,r)
  have hc (i) : S.first q (e i) v = e.repr v i := by
    conv_lhs => rw [← e.sum_repr v]
    rw [map_sum]
    simp [q,map_smul,ho]
  have hq : q.2 ∈ Ioo 0 S.T := hr
  have hgrad (i) : mvfderiv I (fun z => S.f z r) y (e i) = κ i * e.repr v i := by
    rw [← S.V_gradient (q := (y,r)) hr,S.second_symm hr,← S.first_W hr,hw,
      map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
    exact congrArg (κ i * ·) (hc i)
  change S.second q v v = _
  conv_lhs => rhs; rw [← e.sum_repr v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,S.second_symm hq,← S.first_W hq,hw,
    map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,hc,hgrad]
  have := hk i
  field_simp

omit [BoundarylessManifold I M] in
theorem values (hs : s < 0) (y : M) (r : ℝ) (hr : r ∈ Ioo 0 (-s)) :
    let S := D.surface Q hd hs
    S.f y r = D.speed y (s+r) ∧ S.gradientTerm y r = D.gradientTerm y (s+r) ∧
      S.mean y r = D.mean y (s+r) := by
  let S := D.surface Q hd hs
  have ht : s+r < 0 := by linarith [hr.2]
  let e := D.frame (y,s+r) ht
  have hf (z : M) : S.f z r = D.speed z (s+r) := (D.surface_moves Q hd hs).scalar z r hr
  obtain ⟨ho,hw⟩ := D.surface_frame Q hd hs (q := (y,r)) hr
  refine ⟨hf y,?_,S.mean_eq (q := (y,r)) e _ hw⟩
  have hg := gradient_principal (S := S) (y := y) (r := r) hr e
    (D.strict (y,s+r) ht) ho hw
  rw [show (fun z => S.f z r) = (fun z => D.speed z (s+r)) from funext hf] at hg
  rw [gradientTerm,dite_eq_left ht]
  exact hg

omit [BoundarylessManifold I M] in
include Q hd in
/-- All restrictions have the same scalar speed, inverse second fundamental
form term and mean curvature at the corresponding original time. -/
theorem ancient : Ancient I g F D.speed D.gradientTerm D.mean := by
  intro s hs
  refine ⟨D.surface Q hd hs,rfl,rfl,D.principal_flow Q hd hs,?_⟩
  intro y t ht
  have hr : t-s ∈ Ioo 0 (-s) := ⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩
  have hv := D.values Q hd hs y (t-s) hr
  simpa only [show s + (t - s) = t by ring] using hv

/-- Proposition 3.4 on the Euclidean unit sphere. The ambient metric and
its curvature are constructed from the level set ⟪x,x⟫ = 1. -/
theorem proposition_3_4 [CompactSpace M] [Nonempty M] [NeZero n]
    (hF : ConvexOn ℝ (posCone n) F.Φ) :
    (∀ y : M, ∀ t < 0, 0 ≤ deriv (D.speed y) t - D.gradientTerm y t) ∧
    ∀ t₀ : ℝ, 0 < t₀ → ∃ z : M, ∀ y : M, ∀ t ≤ -t₀,
      D.mean y t ≤ (n : ℝ) / F.Φ 1 * D.speed z (-t₀) := by
  obtain ⟨cs, hm, g, ⟨Q⟩⟩ := (FlatForm.euclidean V).exists_quadric
    (τ := 1) (one_pow _) (n := n+1) D.ambient
  have hd : Module.finrank ℝ (Fin (n+1) → ℝ) = Module.finrank ℝ E + 1 := by simp [D.dimension]
  exact AncientSphere.Harnack.proposition_3_4 (D.ancient Q hd) Q.curvature hF

end SphereFlow
end AncientSphere.Harnack
