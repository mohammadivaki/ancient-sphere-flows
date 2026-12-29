module

public import AncientSphere.CurveEvolution
public import AncientSphere.LatitudeAxis

/-!
# Time dependence in Theorem 4.4

At equality in the isoperimetric inequality, the inward normal plus the
geodesic curvature times the position is independent of the material
parameter. Its normalization gives a pole at each time. Since
`K² + L² = 4π²`, the height is `K / (2π)`. Differentiating the equation
of each circle and using `K' = K` shows that the pole is fixed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Curve.Material

variable (P : Material E) (pol : ∀ s < 0, Nonempty (PolarChart P s)) {t x : ℝ}

def axisVector (t : ℝ) := P.N (t,0) + P.k (t,0) • P.X (t,0)

def pole (t : ℝ) := ‖P.axisVector t‖⁻¹ • P.axisVector t

def height (t : ℝ) := P.flow.K t / (2 * π)

private lemma zero_mem : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one

include pol

private lemma integral_charts : ∀ s < 0, Nonempty (Polar P.flow s) :=
  fun s hs => ⟨(pol s hs).some.polar hs⟩

private lemma k_eq (ht : t < 0) (hx : x ∈ J) : P.k (t,x) = P.flow.K t / P.flow.L t :=
  P.flow.constant_curvature (P.integral_charts pol) ht x hx

/-- The Frenet equation and constancy of curvature on each slice. -/
theorem axisVector_eq (ht : t < 0) (hx : x ∈ J) :
    P.N (t,x) + P.k (t,0) • P.X (t,x) = P.axisVector t := by
  let A := fun z => P.N (t,z) + P.k (t,0) • P.X (t,z)
  have hd (z : ℝ) (hz : z ∈ J) : HasDerivAt A 0 z := by
    have hh := (slice_x (P.smoothN (t,z) ht).diff).fun_add
      ((slice_x (P.smoothX (t,z) ht).diff).const_smul (P.k (t,0)))
    have he : P.k (t,z) = P.k (t,0) := (P.k_eq pol ht hz).trans (P.k_eq pol ht zero_mem).symm
    rw [P.normal (t,z) ht,P.parameter (t,z) ht,he,neg_smul,neg_add_cancel] at hh
    exact hh
  have hh := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := A) (f' := fun _ => 0) (C := 0)
    (fun z hz => (hd z hz).hasDerivWithinAt) (fun _ _ => by simp) zero_mem hx
  change A x = A 0
  simpa [sub_eq_zero] using hh

private lemma height_eq (ht : t < 0) : P.height t = P.k (t,0) / ‖P.axisVector t‖ := by
  have ha : ‖P.axisVector t‖ ^ 2 = 1 + P.k (t,0) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,axisVector,inner_add_left,inner_add_right,
      inner_add_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_right,real_inner_comm (P.N (t,0)) (P.X (t,0)),P.perpX _ ht,
      P.unitN _ ht,P.unitX _ ht]
    ring
  have hk := (eq_div_iff (P.flow.length_pos ht).ne').mp (P.k_eq pol ht zero_mem)
  have hq := P.flow.q_eq (P.integral_charts pol) ht
  unfold Flow.q at hq
  have he : P.flow.L t * ‖P.axisVector t‖ = 2 * π := by
    apply (sq_eq_sq₀ (mul_nonneg (P.flow.length_pos ht).le (norm_nonneg _)) (by positivity)).mp
    rw [mul_pow,ha]
    rw [← hk,mul_pow] at hq
    linarith
  rw [P.k_eq pol ht zero_mem,height,← he,div_eq_mul_inv, mul_inv]
  ring

/-- The equality case in the proof of Theorem 4.4, with the pole and height explicit. -/
theorem circle (ht : t < 0) :
    ‖P.pole t‖ = 1 ∧ P.height t ∈ Ico (0 : ℝ) 1 ∧
      (fun x => P.X (t,x)) '' J = {z : E | ‖z‖ = 1 ∧ ⟪z,P.pole t⟫ = P.height t} := by
  let : Nonempty J := ⟨⟨0,zero_mem⟩⟩
  have hh := (P.closed t ht).spherical_center (P.convex (t,0) ht)
    (A := P.axisVector t) (fun x => P.axisVector_eq pol ht x.property)
  rw [P.height_eq pol ht,show (fun x => P.X (t,x)) '' J =
      Set.range (fun x : J => P.X (t,x)) by ext z; simp]
  exact hh

private lemma pole_diff (ht : t < 0) : DifferentiableAt ℝ P.pole t := by
  have hA : DifferentiableAt ℝ P.axisVector t :=
    (slice_t (P.smoothN (t,0) ht).diff).differentiableAt.add
      ((slice_t (P.smoothK (t,0) ht).diff).differentiableAt.smul
        (slice_t (P.smoothX (t,0) ht).diff).differentiableAt)
  have hn : P.axisVector t ≠ 0 := by
    intro hz
    have hu := (P.circle pol ht).1
    simp [pole,hz] at hu
  exact ((hA.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hA

omit pol in
theorem height_deriv (ht : t < 0) : HasDerivAt P.height (P.height t) t :=
  (P.flow.total_deriv ht).div_const _

private lemma velocity_component (ht : t < 0) (hx : x ∈ J) :
    ⟪P.k (t,x) • P.N (t,x),P.pole t⟫ = P.height t := by
  have he : P.k (t,x) = P.k (t,0) := (P.k_eq pol ht hx).trans (P.k_eq pol ht zero_mem).symm
  rw [P.height_eq pol ht,pole,← P.axisVector_eq pol ht hx,
    real_inner_smul_left,real_inner_smul_right,inner_add_right,
    real_inner_smul_right,P.unitN _ ht,P.perpX _ ht,he,div_eq_mul_inv]
  ring

private lemma on_circle (ht : t < 0) (hx : x ∈ J) :
    ⟪P.X (t,x),P.pole t⟫ = P.height t := by
  have h : P.X (t,x) ∈ (fun y => P.X (t,y)) '' J := ⟨x,hx,rfl⟩
  rw [(P.circle pol ht).2.2] at h
  exact h.2

/-- Differentiating the equation of the circle annihilates the derivative
of the pole in every position direction. -/
private lemma orthogonal_pole_deriv (ht : t < 0) (hx : x ∈ J) :
    ⟪P.X (t,x),deriv P.pole t⟫ = 0 := by
  have dX := slice_t (P.smoothX (t,x) ht).diff
  rw [P.velocity _ ht] at dX
  have hh : HasDerivAt (fun s => ⟪P.X (s,x),P.pole s⟫) (P.height t) t := by
    apply (P.height_deriv ht).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs using P.on_circle pol hs hx
  have he := (dX.inner ℝ (P.pole_diff pol ht).hasDerivAt).unique hh
  rw [P.velocity_component pol ht hx] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

theorem pole_deriv (ht : t < 0) : deriv P.pole t = 0 := by
  obtain ⟨he,hc,hcircle⟩ := P.circle pol ht
  have hh : HasDerivAt (fun s => ⟪P.pole s,P.pole s⟫) 0 t := by
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp [(P.circle pol hs).1]
  have hd := (P.pole_diff pol ht).hasDerivAt
  have hperp : ⟪deriv P.pole t,P.pole t⟫ = 0 := by
    have hh' := (hd.inner ℝ hd).unique hh
    rw [real_inner_comm (deriv P.pole t)] at hh'
    linarith
  have hax : deriv P.pole t = ⟪deriv P.pole t,P.pole t⟫ • P.pole t := by
    apply latitude_axis (d := 0) he hc
    intro z hz hze
    have hmem : z ∈ (fun x => P.X (t,x)) '' J := by rw [hcircle]; exact ⟨hz,hze⟩
    obtain ⟨x,hx,rfl⟩ := hmem
    exact P.orthogonal_pole_deriv pol ht hx
  rwa [hperp,zero_smul] at hax

theorem pole_eq (ht : t < 0) : P.pole t = P.pole (-1) :=
  isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio _).isPreconnected
    (fun s hs => (P.pole_diff pol hs).differentiableWithinAt)
    (fun s hs => P.pole_deriv pol hs) ht (show (-1:ℝ) < 0 by norm_num)

omit pol in
theorem height_exp (ht : t < 0) : P.height t = P.height (-1) * exp 1 * exp t := by
  let f := fun s => P.height s * exp (-s)
  have he (s : ℝ) (hs : s < 0) : HasDerivAt f 0 s := by
    convert (P.height_deriv hs).mul ((hasDerivAt_id' s).neg.exp) using 1
    ring
  have heq : f t = f (-1) := isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio _).isPreconnected
    (fun s hs => (he s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (he s hs).deriv) ht (show (-1:ℝ) < 0 by norm_num)
  simpa [f,exp_neg,(exp_pos t).ne'] using congrArg (· * exp t) heq

private lemma stationary (hz : P.height (-1) * exp 1 = 0)
    (ht : t < 0) (hx : x ∈ J) : P.X (t,x) = P.X (-1,x) := by
  have hd (s : ℝ) (hs : s < 0) : HasDerivAt (fun z => P.X (z,x)) 0 s := by
    have hh := P.height_exp hs
    rw [hz,zero_mul,height] at hh
    have hk : P.flow.K s = 0 := (div_eq_zero_iff.mp hh).resolve_right (by positivity)
    have h := slice_t (P.smoothX (s,x) hs).diff
    rw [P.velocity _ hs,P.k_eq pol hs hx,hk,zero_div,zero_smul] at h
    exact h
  exact isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio _).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht (show (-1:ℝ) < 0 by norm_num)

end Curve.Material

/-- Theorem 4.4 for the entire family. In the first case every material
point is stationary. In the second case the geodesic radius decreases
strictly about a fixed pole. Extinction at zero need not be assumed. -/
theorem theorem_4_4_motion (P : Curve.Material E)
    (pol : ∀ s < 0, Nonempty (Curve.PolarChart P s)) :
    ∃ e : E, ‖e‖ = 1 ∧
      ((∀ t < 0, (fun x => P.X (t,x)) '' Curve.J = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}) ∧
        (∀ t < 0, ∀ x ∈ Curve.J, P.X (t,x) = P.X (-1,x)) ∨
      ∃ C ∈ Ioc (0 : ℝ) 1, StrictAntiOn (fun t => arccos (C * exp t)) (Iio (0:ℝ)) ∧
        ∀ t < 0, (fun x => P.X (t,x)) '' Curve.J = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = C * exp t}) := by
  let C := P.height (-1) * exp 1
  have h₀ := P.circle pol (show (-1:ℝ) < 0 by norm_num)
  have hc : 0 ≤ C := mul_nonneg h₀.2.1.1 (exp_pos _).le
  have he (t : ℝ) (ht : t < 0) : C * exp t < 1 := by
    rw [show C * exp t = P.height t from (P.height_exp ht).symm]
    exact (P.circle pol ht).2.1.2
  have hcircle (t : ℝ) (ht : t < 0) :
      (fun x => P.X (t,x)) '' Curve.J =
        {z : E | ‖z‖ = 1 ∧ ⟪z,P.pole (-1)⟫ = C * exp t} := by
    rw [← P.pole_eq pol ht,show C * exp t = P.height t from (P.height_exp ht).symm]
    exact (P.circle pol ht).2.2
  refine ⟨_,h₀.1,?_⟩
  rcases hc.eq_or_lt with hz | hp
  · left
    exact ⟨fun t ht => by simpa [← hz] using hcircle t ht,
      fun t ht x hx => P.stationary pol hz.symm ht hx⟩
  right
  refine ⟨C,⟨hp,?_⟩,?_,hcircle⟩
  · by_contra! h
    have hh := he (log C⁻¹) (log_neg (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ h))
    rw [exp_log (inv_pos.mpr hp),mul_inv_cancel₀ hp.ne'] at hh
    exact lt_irrefl _ hh
  · intro s hs t ht hst
    exact arccos_lt_arccos (by linarith [mul_pos hp (exp_pos s)])
      (mul_lt_mul_of_pos_left (exp_lt_exp.mpr hst) hp) (he t ht).le

end AncientSphere
