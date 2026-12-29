module

public import AncientSphere.BundleLift

/-!
# Principal coordinates in a material chart
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}
    [FiniteDimensional ℝ E] [NeZero n] {A : Patch P N y n}


open Variation (Smooth)
namespace Site

variable (S : Site F K k A t z)

def β (u : V n) := S.Q.b u.2
def g (_S : Site F K k A t z) := proj (jacobian P A.p t z) ∘ P t ∘ A.p
def ξ (w : D n) := (t,S.g w)

omit [NeZero n] in
theorem smooth_g : Smooth S.g z := by
  filter_upwards [Metric.isOpen_ball.mem_nhds S.hz] with q hq
  exact (proj _).contDiff.contDiffAt.comp q (A.sliceX S.ht hq)

theorem derivative_g : fderiv ℝ S.g z = ContinuousLinearMap.id ℝ (D n) := by
  rw [g, fderiv_comp _ (proj _).differentiableAt
    ((A.sliceX S.ht S.hz).differentiableAt (by simp)),(proj _).fderiv]
  exact ContinuousLinearMap.ext fun w => proj_left S.B.injective w

omit [NeZero n] in
theorem smooth_β : Smooth S.β (t,0) := by
  filter_upwards [(continuous_snd.tendsto (t,(0:D n))).eventually S.Q.smooth] with u hu
  exact hu.comp u contDiffAt_snd

omit [NeZero n] in
theorem derivative_β (i : Fin n) : Variation.D (S.v i) S.β (t,0) = S.B.u i := by
  have hb : DifferentiableAt ℝ S.Q.b (Prod.snd (t,(0:D n))) := S.Q.smooth.diff
  rw [Variation.D,show S.β = S.Q.b ∘ Prod.snd from rfl, fderiv_comp _ hb
    differentiableAt_snd,S.Q.derivative]
  rw [hasFDerivAt_snd.fderiv]
  rfl

theorem span (d : D n) (hd : d ≠ 0) : ∃ i, ⟪d,Variation.D (S.v i) S.β (t,0)⟫ ≠ 0 := by
  by_contra! h
  simp only [S.derivative_β] at h
  have he := congrArg (fun w : D n => ⟪d,w⟫) (S.B.expand d)
  simp only [inner_sum,real_inner_smul_right,h,mul_zero,Finset.sum_const_zero] at he
  exact hd (inner_self_eq_zero.mp he.symm)

def coords : TraceExtension.Coordinates (V n) E (B := D n) F (fun s => k s ∘ A.p) t z where
  toData := S.toData
  β := S.β
  center := S.Q.center
  regular := S.smooth_β
  span := S.span
  ξ := S.ξ
  center' := by
    have h := S.Q.right.self_of_nhds
    rw [S.Q.center] at h
    exact Prod.ext rfl h
  regular' := S.smooth_g.mono fun _ h => contDiffAt_const.prodMk h
  tuple := S.Q.left.mono fun w h => congrArg (fun u => k t (A.p u)) h.symm
  timeK := Eventually.of_forall fun s => (S.timeK s).symm
  spaceK := fun i => Eventually.of_forall fun r => by
    change S.Q.curv k ((t,0) + r • S.v i) = k t (A.p (S.β ((t,0) + r • S.v i)))
    rw [v,space_line]
    rfl

include S in
theorem mean_derivative :
    DifferentiableAt ℝ (fun w => ∑ i, k t (A.p w) i) z := by
  let R := S.coords
  have hd : DifferentiableAt ℝ (TraceExtension.mean ∘ R.K) (R.ξ z) := by
    rw [R.center']
    exact R.smooth_mean.diff
  exact (hd.comp z R.regular'.diff).congr_of_eventuallyEq
    (R.tuple.mono fun _ h => congrArg TraceExtension.mean h)

include S in
omit [NeZero n] in
theorem speed_derivative : DifferentiableAt ℝ (fun s => F (k s (A.p z))) t := by
  exact ((Variation.line_derivative (r := t) (time n) S.smooth_speed.diff).congr_of_eventuallyEq
    (Eventually.of_forall fun s => congrArg F (S.timeK s).symm)).differentiableAt
end Site

variable (A : Patch P N y n) (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0)

include f hJ in
theorem Patch.site (ht : t < 0) (hz : z ∈ Metric.ball 0 2) :
    Nonempty (Site F K k A t z) := by
  obtain ⟨B,_⟩ := A.principal f hJ ht hz
  obtain ⟨Q⟩ := A.coordinates f hJ ht hz
  exact ⟨⟨f,hJ,ht,hz,Q,B⟩⟩

include f hJ in
theorem Family.speed_derivative (ht : t < 0) (y : Y) :
    DifferentiableAt ℝ (fun s => F (k s y)) t := by
  obtain ⟨A⟩ := f.patches y
  obtain ⟨S⟩ := A.site f hJ ht (Metric.mem_ball_self (by norm_num))
  simpa only [A.center] using S.speed_derivative

include f hJ in
theorem Family.principalCharts (ht : t < 0) :
    Pinching.PrincipalCharts (P t) (N t) (k t) := by
  constructor
  intro y
  obtain ⟨A⟩ := f.patches y
  let T := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let U := T ⁻¹' Metric.ball 0 2
  refine ⟨U,A.p ∘ T,Metric.isOpen_ball.preimage T.continuous,
    ((convex_ball (0:D n) (2:ℝ)).linear_preimage T.toLinearEquiv.toLinearMap).isPreconnected,?_,?_⟩
  · apply mem_of_superset A.covers
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨T.symm z,?_,by simp⟩
    change T (T.symm z) ∈ Metric.ball 0 2
    rw [T.apply_symm_apply]
    exact Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 2) hz
  intro w hw
  change T w ∈ Metric.ball 0 2 at hw
  obtain ⟨S⟩ := A.site f hJ ht hw
  have hp := A.sliceX ht hw
  have hn := A.sliceN ht hw
  refine ⟨(hp.comp w T.contDiff.contDiffAt).of_le (by simp),
    (hn.comp w T.contDiff.contDiffAt).of_le (by simp),
    S.mean_derivative.comp w T.differentiableAt,?_,?_⟩
  · change Function.Injective (fderiv ℝ ((P t ∘ A.p) ∘ T) w)
    rw [fderiv_comp _ (hp.differentiableAt (by simp)) T.differentiableAt,T.fderiv]
    exact S.B.injective.comp T.injective
  refine ⟨S.B.basis.map T.symm.toLinearEquiv,?_⟩
  intro i
  rw [Module.Basis.map_apply,Frame.basis_apply]
  change fderiv ℝ ((N t ∘ A.p) ∘ T) w (T.symm _) = _ • fderiv ℝ ((P t ∘ A.p) ∘ T) w (T.symm _)
  rw [fderiv_comp _ (hp.differentiableAt (by simp)) T.differentiableAt,
    fderiv_comp _ (hn.differentiableAt (by simp)) T.differentiableAt,T.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,T.apply_symm_apply]
  exact S.B.eigen i
end AncientSphere.Bundle
