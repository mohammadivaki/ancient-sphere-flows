module

public import AncientSphere.BundleTrace

/-!
# The coefficients of the parabolic operator in a material chart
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


open ContinuousLinearMap

omit [NeZero n] in
theorem continuousAt_proj {J : D n →L[ℝ] E} (h : Function.Injective J) : ContinuousAt proj J := by
  have ha : ContinuousAt (fun L : D n →L[ℝ] E => adjoint L) J := adjoint.continuous.continuousAt
  have hg : ContinuousAt gram J := ha.clm_comp continuousAt_id
  exact ((gram_invertible h).contDiffAt_map_inverse (n := ∞)).continuousAt.comp hg |>.clm_comp ha

namespace Patch
variable (A : Patch P N y n)

def project (p : V n) := proj (jacobian P A.p p.1 p.2)
def symbol (p : V n) (d : D n) := ∑ a, ⟪d,A.project p (stdOrthonormalBasis ℝ E a)⟫^2
def trace (p : V n) := ∑ a, ‖A.project p (stdOrthonormalBasis ℝ E a)‖^2
def secondX := fderiv ℝ (fderiv ℝ (pull A.p P))
def drift (p : V n) := -A.project p (∑ a,
    let v := spatial (A.project p (stdOrthonormalBasis ℝ E a))
    A.secondX p v v)

omit [NeZero n] [FiniteDimensional ℝ E] in
theorem jacobian_continuous (ht : t < 0) (hz : z ∈ Metric.ball 0 2) :
    ContinuousAt (fun p : V n => jacobian P A.p p.1 p.2) (t,z) := by
  have h := A.smoothX ht hz
  have ha := (h.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt
  have hc := ha.clm_comp (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ (D n)))
  apply hc.congr
  filter_upwards [h] with p hp
  exact ContinuousLinearMap.ext fun w => (jacobian_eq (p := A.p) (P := P)
    (t := p.1) (z := p.2) (hp.differentiableAt (by simp)) w).symm

omit [NeZero n] [FiniteDimensional ℝ E] in
theorem continuous_secondX :
    ContinuousOn A.secondX (Iio 0 ×ˢ Metric.closedBall 0 1) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have h := A.smoothX (t := t) (z := z) ht (ball_large hz)
  exact ((h.self_of_nhds.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).continuousAt.continuousWithinAt

variable (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0)
include f hJ

theorem project_continuous :
    ContinuousOn A.project (Iio 0 ×ˢ Metric.closedBall 0 1) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  obtain ⟨B,_⟩ := A.principal f hJ (t := t) (z := z) ht (ball_large hz)
  exact ((continuousAt_proj B.injective).comp (f := fun p : V n => jacobian P A.p p.1 p.2)
    (A.jacobian_continuous ht (ball_large hz))).continuousWithinAt

theorem symbol_continuous : ContinuousOn (fun p : V n × D n => A.symbol p.1 p.2)
    ((Iio 0 ×ˢ Metric.closedBall 0 1) ×ˢ Metric.sphere 0 1) := by
  refine continuousOn_finsetSum _ fun a _ => ?_
  have h := (A.project_continuous f hJ).clm_apply (continuousOn_const (c := stdOrthonormalBasis ℝ E a))
  have hd : ContinuousOn (fun p : V n × D n => A.project p.1 (stdOrthonormalBasis ℝ E a))
      ((Iio 0 ×ˢ Metric.closedBall 0 1) ×ˢ Metric.sphere 0 1) :=
    h.comp continuousOn_fst (fun _ hp => hp.1)
  exact (continuousOn_snd.inner hd).pow 2

theorem trace_continuous :
    ContinuousOn A.trace (Iio 0 ×ˢ Metric.closedBall 0 1) := by
  refine continuousOn_finsetSum _ fun a _ => ?_
  exact ((A.project_continuous f hJ).clm_apply continuousOn_const).norm.pow 2

theorem drift_continuous :
    ContinuousOn A.drift (Iio 0 ×ˢ Metric.closedBall 0 1) := by
  have hc := A.project_continuous f hJ
  apply ContinuousOn.neg
  apply hc.clm_apply
  refine continuousOn_finsetSum _ fun a _ => ?_
  have hd : ContinuousOn (fun p => spatial (A.project p (stdOrthonormalBasis ℝ E a)))
      (Iio 0 ×ˢ Metric.closedBall 0 1) :=
    continuousOn_const.prodMk (hc.clm_apply continuousOn_const)
  exact (A.continuous_secondX.clm_apply hd).clm_apply hd
end Patch


namespace Site
variable (S : Site F K k A t z)

theorem symbol :
    (fun d : D n => ∑ i, ⟪d,Variation.D (S.v i) S.β (t,0)⟫^2) = A.symbol (t,z) := by
  funext d
  simp only [S.derivative_β,Patch.symbol,Patch.project,pow_two]
  exact S.B.trace (stdOrthonormalBasis ℝ E) (innerSL ℝ d) (ContinuousLinearMap.mul ℝ ℝ)

theorem trace :
    (∑ i, ‖Variation.D (S.v i) S.β (t,0)‖^2) = A.trace (t,z) := by
  simp only [S.derivative_β,Patch.trace,Patch.project,← real_inner_self_eq_norm_sq]
  exact S.B.trace (stdOrthonormalBasis ℝ E) (ContinuousLinearMap.id ℝ _) (innerSL ℝ)

theorem drift : (∑ i, Variation.D2 (S.v i) S.β (t,0)) = A.drift (t,z) := by
  have he := S.B.trace (stdOrthonormalBasis ℝ E) (ContinuousLinearMap.inr ℝ ℝ (D n))
    (A.secondX (t,z))
  simp only [S.second_β,Finset.sum_neg_distrib,← map_sum]
  exact congrArg (fun q => -(A.project (t,z) q)) he
end Site

theorem Family.chart (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0) (y : Y) :
    Nonempty (TraceExtension.Chart (V n) E (D n) F k y) := by
  obtain ⟨A⟩ := f.patches y
  refine ⟨{
    φ := A.p
    center := A.center
    covers := A.covers
    continuous := A.continuous.mono (fun _ h => ball_large h)
    symbol := A.symbol
    trace := A.trace
    drift := A.drift
    csymbol := A.symbol_continuous f hJ
    ctrace := A.trace_continuous f hJ
    cdrift := A.drift_continuous f hJ
    frames := ?_ }⟩
  intro t ht z hz
  obtain ⟨S⟩ := A.site f hJ ht (ball_large hz)
  exact ⟨S.coords,S.symbol,S.trace,S.drift⟩

end AncientSphere.Bundle
