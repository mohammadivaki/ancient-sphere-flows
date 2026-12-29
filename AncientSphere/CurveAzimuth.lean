module

public import AncientSphere.CurveFrame

/-!
# Geodesic polar coordinates of a convex spherical curve

Project the position on the equator about an interior pole and normalize
it to obtain Y. The tangent and inward normal determine the angles in
the polar frame and its positively oriented azimuthal vector Z.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere.Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A regular simple spherical curve at one time, with its unit tangent,
its inward unit normal, and an interior pole. -/
structure Slice (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : ℝ → E
  T : ℝ → E
  N : ℝ → E
  v : ℝ → ℝ
  e : E
  dim : Module.finrank ℝ E = 3
  unit : ⟪e,e⟫ = 1
  frame : ∀ x, Frame3 (X x) (T x) (N x)
  hem : ∀ x, 0 ≤ ⟪X x,e⟫
  inward : ∀ x, 0 < ⟪N x,e⟫
  support : ∀ x y, 0 ≤ ⟪X x,N y⟫
  derivX : ∀ x, HasDerivAt X (v x • T x) x
  diffT : Differentiable ℝ T
  diffN : Differentiable ℝ N
  speed : ∀ x, 0 < v x
  cont : Continuous v
  closedX : X 1 = X 0
  closedT : T 1 = T 0
  closedN : N 1 = N 0
  simple : ∀ x ∈ Ioo (0:ℝ) 1, X x ≠ X 0

namespace Slice

variable (S : Slice E)

def r (x : ℝ) := arccos ⟪S.X x,S.e⟫

def a (x : ℝ) := arctan (-⟪S.T x,S.e⟫ / ⟪S.N x,S.e⟫)

def Y (x : ℝ) := (sin (S.r x))⁻¹ • (S.X x - cos (S.r x) • S.e)

def Z (x : ℝ) := cos (S.a x) • S.T x + sin (S.a x) • S.N x

def angularSpeed (x : ℝ) := S.v x * cos (S.a x) / sin (S.r x)

lemma projection (x : ℝ) :
    ⟪S.X x,S.e⟫^2 + ⟪S.T x,S.e⟫^2 + ⟪S.N x,S.e⟫^2 = 1 :=
  ((S.frame x).squares S.dim S.e).trans S.unit

lemma height_lt (x : ℝ) : ⟪S.X x,S.e⟫ < 1 := by
  nlinarith [S.projection x,sq_nonneg ⟪S.T x,S.e⟫,sq_pos_of_pos (S.inward x)]

lemma radius_bounds (x : ℝ) : 0 < S.r x ∧ S.r x < π :=
  ⟨arccos_pos.mpr (S.height_lt x),arccos_lt_pi.mpr (by linarith [S.hem x])⟩

lemma cos_r (x : ℝ) : cos (S.r x) = ⟪S.X x,S.e⟫ :=
  cos_arccos (by linarith [S.hem x]) (S.height_lt x).le

lemma sin_r (x : ℝ) : 0 < sin (S.r x) := sin_pos_of_mem_Ioo (S.radius_bounds x)

lemma cos_a (x : ℝ) : 0 < cos (S.a x) := cos_arctan_pos _

lemma projection_sq (x : ℝ) :
    ⟪S.T x,S.e⟫^2 + ⟪S.N x,S.e⟫^2 = sin (S.r x)^2 := by
  have hh := sin_sq_add_cos_sq (S.r x)
  rw [S.cos_r] at hh
  linarith [S.projection x]

lemma normal_radial (x : ℝ) : ⟪S.N x,S.e⟫ = sin (S.r x) * cos (S.a x) := by
  have hp := S.inward x
  have hh : √(1 + (-⟪S.T x,S.e⟫ / ⟪S.N x,S.e⟫)^2) =
      sin (S.r x) / ⟪S.N x,S.e⟫ := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (div_pos (S.sin_r x) hp).le]
    field_simp
    linarith [S.projection_sq x]
  rw [a,cos_arctan,hh]
  field_simp [(S.sin_r x).ne']

lemma tangent_radial (x : ℝ) : ⟪S.T x,S.e⟫ = -sin (S.r x) * sin (S.a x) := by
  have h : sin (S.a x) / cos (S.a x) = -⟪S.T x,S.e⟫ / ⟪S.N x,S.e⟫ := by
    rw [← tan_eq_sin_div_cos,a,tan_arctan]
  rw [S.normal_radial x] at h
  have hp := S.sin_r x
  have hp' := S.cos_a x
  field_simp at h
  linarith

lemma position (x : ℝ) : S.X x = cos (S.r x) • S.e + sin (S.r x) • S.Y x := by
  rw [Y,smul_inv_smul₀ (S.sin_r x).ne']
  abel

lemma equatorial (x : ℝ) : ⟪S.Y x,S.e⟫ = 0 := by
  rw [Y,real_inner_smul_left,inner_sub_left,real_inner_smul_left,S.unit,S.cos_r]
  ring

lemma perp (x : ℝ) : ⟪S.Z x,S.e⟫ = 0 := by
  rw [Z,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    S.tangent_radial,S.normal_radial]
  ring

lemma tangent_angular (x : ℝ) : ⟪S.T x,S.Z x⟫ = cos (S.a x) := by
  rw [Z,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    (S.frame x).tt,(S.frame x).tn]
  ring

lemma frame_polar (x : ℝ) : Frame3 S.e (S.Y x) (S.Z x) := by
  refine ⟨S.unit,?_,?_,(real_inner_comm _ _).trans (S.equatorial x),S.perp x,?_⟩
  · have hh : ⟪S.e,S.X x⟫ = ⟪S.X x,S.e⟫ := real_inner_comm _ _
    rw [Y,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
      inner_sub_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,(S.frame x).xx,S.unit,hh,← S.cos_r]
    field_simp [(S.sin_r x).ne']
    linarith [sin_sq_add_cos_sq (S.r x)]
  · rw [Z,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,(S.frame x).nn,(S.frame x).tn,(S.frame x).nt,(S.frame x).tt]
    linarith [sin_sq_add_cos_sq (S.a x)]
  · have hh : ⟪S.e,S.Z x⟫ = 0 := (real_inner_comm _ _).trans (S.perp x)
    rw [Y,real_inner_smul_left,inner_sub_left,real_inner_smul_left,hh,Z,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,(S.frame x).xt,(S.frame x).xn]
    ring

lemma diffX : Differentiable ℝ S.X := fun x => (S.derivX x).differentiableAt

lemma diff_r : Differentiable ℝ S.r := by
  intro x
  have hh : DifferentiableAt ℝ (fun z => ⟪S.X z,S.e⟫) x :=
    (S.diffX x).inner ℝ (differentiableAt_const _)
  exact (hasDerivAt_arccos (by linarith [S.hem x] : ⟪S.X x,S.e⟫ ≠ -1)
    (S.height_lt x).ne).differentiableAt.comp x hh

lemma diff_a : Differentiable ℝ S.a := by
  intro x
  have ht : DifferentiableAt ℝ (fun z => ⟪S.T z,S.e⟫) x :=
    (S.diffT x).inner ℝ (differentiableAt_const _)
  have hn : DifferentiableAt ℝ (fun z => ⟪S.N z,S.e⟫) x :=
    (S.diffN x).inner ℝ (differentiableAt_const _)
  exact (ht.neg.div hn (S.inward x).ne').arctan

lemma diff_Y : Differentiable ℝ S.Y := by
  intro x
  exact ((S.diff_r x).sin.inv (S.sin_r x).ne').smul
    ((S.diffX x).sub ((S.diff_r x).cos.smul (differentiableAt_const _)))

lemma diff_Z : Differentiable ℝ S.Z := fun x =>
  ((S.diff_a x).cos.smul (S.diffT x)).add ((S.diff_a x).sin.smul (S.diffN x))

lemma angularSpeed_pos (x : ℝ) : 0 < S.angularSpeed x :=
  div_pos (mul_pos (S.speed x) (S.cos_a x)) (S.sin_r x)

lemma angularSpeed_cont : Continuous S.angularSpeed :=
  (S.cont.mul (continuous_cos.comp S.diff_a.continuous)).div
    (continuous_sin.comp S.diff_r.continuous) (fun x => (S.sin_r x).ne')

private lemma deriv_component (x : ℝ) : ⟪S.Z x,deriv S.Y x⟫ = S.angularSpeed x := by
  have hr := (S.diff_r x).hasDerivAt
  have hh := (hr.cos.smul_const S.e).fun_add (hr.sin.smul (S.diff_Y x).hasDerivAt)
  have he := (S.derivX x).unique (hh.congr_of_eventuallyEq (Eventually.of_forall S.position))
  have hz := congrArg (fun w => ⟪w,S.Z x⟫) he
  rw [real_inner_smul_left,S.tangent_angular,inner_add_left,real_inner_smul_left,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,
    (S.frame_polar x).xn,(S.frame_polar x).tn,real_inner_comm (S.Z x) (deriv S.Y x)] at hz
  rw [angularSpeed,eq_div_iff (S.sin_r x).ne']
  linarith

private lemma deriv_equatorial {f : ℝ → E} (hd : Differentiable ℝ f)
    (h : ∀ x, ⟪f x,S.e⟫ = 0) (x : ℝ) : ⟪S.e,deriv f x⟫ = 0 := by
  have hp : HasDerivAt (fun y => ⟪f y,S.e⟫) 0 x :=
    (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall h)
  have he := ((hd x).hasDerivAt.inner ℝ (hasDerivAt_const x S.e)).unique hp
  rw [inner_zero_right,zero_add,real_inner_comm] at he
  exact he

theorem deriv_Y (x : ℝ) : HasDerivAt S.Y (S.angularSpeed x • S.Z x) x := by
  apply (S.diff_Y x).hasDerivAt.congr_deriv
  have hh := (S.frame_polar x).expand S.dim (deriv S.Y x)
  rw [S.deriv_equatorial S.diff_Y S.equatorial,
    unit_tangent (S.diff_Y x).hasDerivAt (fun y => (S.frame_polar y).tt),
    S.deriv_component,zero_smul,zero_smul,zero_add,zero_add] at hh
  exact hh

theorem deriv_Z (x : ℝ) : HasDerivAt S.Z (-(S.angularSpeed x) • S.Y x) x := by
  apply (S.diff_Z x).hasDerivAt.congr_deriv
  have hp : HasDerivAt (fun y => ⟪S.Y y,S.Z y⟫) 0 x :=
    (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (S.frame_polar y).tn)
  have he := ((S.deriv_Y x).inner ℝ (S.diff_Z x).hasDerivAt).unique hp
  rw [real_inner_smul_left,(S.frame_polar x).nn,mul_one] at he
  have hh := (S.frame_polar x).expand S.dim (deriv S.Z x)
  rw [S.deriv_equatorial S.diff_Z S.perp,
    unit_tangent (S.diff_Z x).hasDerivAt (fun y => (S.frame_polar y).nn),
    eq_neg_of_add_eq_zero_left he,zero_smul,zero_smul,zero_add,add_zero] at hh
  exact hh

/-- The two supporting hemispheres preclude a second boundary point on
a meridian from the interior pole. -/
theorem meridian_order {x y : ℝ} (h : S.Y x = S.Y y) : S.r x ≤ S.r y := by
  have hh := S.support x y
  have he := (S.frame y).xn
  rw [S.position x,inner_add_left,real_inner_smul_left,real_inner_smul_left,h] at hh
  rw [S.position y,inner_add_left,real_inner_smul_left,real_inner_smul_left] at he
  by_contra! hgt
  have hs : 0 < sin (S.r x - S.r y) := sin_pos_of_mem_Ioo
    ⟨sub_pos.mpr hgt,by linarith [(S.radius_bounds x).2,(S.radius_bounds y).1]⟩
  have hp := mul_pos hs (show 0 < ⟪S.e,S.N y⟫ by rw [real_inner_comm]; exact S.inward y)
  rw [sin_sub] at hp
  have hx := congrArg (fun a => sin (S.r x) * a) he
  nlinarith [mul_nonneg (S.sin_r y).le hh]

theorem closed_r : S.r 1 = S.r 0 := by simp only [r,S.closedX]
theorem closed_a : S.a 1 = S.a 0 := by simp only [a,S.closedT,S.closedN]

theorem angle_exists :
    ∃ θ : ℝ → ℝ, (∀ x, HasDerivAt θ (S.angularSpeed x) x) ∧ θ 1 = θ 0 + 2 * π := by
  apply one_turn S.angularSpeed_cont S.angularSpeed_pos S.deriv_Y S.deriv_Z
    (S.frame_polar 0).tt (S.frame_polar 1).tn
  · simp only [Y,S.closed_r,S.closedX]
  · intro x hx hh
    have hr := le_antisymm (S.meridian_order hh) (S.meridian_order hh.symm)
    apply S.simple x hx
    rw [S.position x,S.position 0,hr,hh]

end Slice
end AncientSphere.Curve
