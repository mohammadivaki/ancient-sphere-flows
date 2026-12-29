module

public import AncientSphere.Examples

/-!
# Examples 7.1 and 7.2

The planar level sets are the Angenent ovals and a family of homothetic ellipses.
The time variable ranges over all negative real numbers.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace AncientSphere.Examples

def strip := Ioo (-(π / 2)) (π / 2)

def oval : Level := fun t x y => exp t * cosh y - cos x

def ovalCurvature : Level := fun t x y =>
  levelSphereCurvature x y (sin x) (exp t * sinh y) (cos x) (cos x)

private theorem oval_first (t x y : ℝ) :
    First oval t x y (exp t * cosh y) (sin x) (exp t * sinh y) := by
  intro T X Y u i j l ht hx hy dT dX dY
  exact ((dT.exp.fun_mul dY.cosh).sub dX.cos).congr_deriv (by rw [ht, hx, hy]; ring)

private theorem oval_second (t x y : ℝ) (he : exp t * cosh y = cos x) :
    Second oval t x y (sin x) (exp t * sinh y) (cos x) (cos x) := by
  intro X Y u i j l m hx hy hX hY dX dY ddX ddY
  have d := ((dY.sinh.fun_mul ddY).const_mul (exp t)).add (dX.sin.fun_mul ddX)
  apply (d.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [hX, hY] with z hXz hYz
    have e := ((hYz.hasDerivAt.cosh.const_mul (exp t)).fun_sub hXz.hasDerivAt.cos).deriv
    unfold oval
    simpa only [Pi.add_apply, neg_mul, sub_neg_eq_add] using e
  rw [hx, hy, dX.deriv, dY.deriv]
  linear_combination j ^ 2 * he

theorem oval_grad {t x y : ℝ} (he : exp t * cosh y = cos x) :
    gradLength (sin x) (exp t * sinh y) ^ 2 = 1 - exp t ^ 2 := by
  unfold gradLength
  rw [sq_sqrt (by positivity), mul_pow, sinh_sq, ← sub_eq_of_eq_add (sin_sq_add_cos_sq x).symm,
    ← he]
  ring

theorem oval_planar_curvature {t x y : ℝ} (ht : t < 0)
    (he : exp t * cosh y = cos x) :
    levelCurvature (sin x) (exp t * sinh y) (cos x) (cos x) =
      cos x / gradLength (sin x) (exp t * sinh y) := by
  have hg := oval_grad he
  have hp : 0 < gradLength (sin x) (exp t * sinh y) := by
    have h : 0 < 1 - exp t ^ 2 := by nlinarith [exp_pos t, exp_lt_one_iff.mpr ht]
    nlinarith [show 0 ≤ gradLength (sin x) (exp t * sinh y) from sqrt_nonneg _]
  have hq : gradLength (sin x) (exp t * sinh y) ^ 2 =
      sin x ^ 2 + (exp t * sinh y) ^ 2 := sq_sqrt (by positivity)
  unfold levelCurvature
  field_simp
  rw [hq]
  ring

private theorem oval_transverse {t x y : ℝ} (ht : t < 0) (hx : x ∈ strip)
    (he : exp t * cosh y = cos x) :
    0 < sin x * x + exp t * sinh y * y := by
  have hxx (hx0 : x ≠ 0) : 0 < sin x * x := by
    rcases lt_or_gt_of_ne hx0 with h|h
    · exact mul_pos_of_neg_of_neg (sin_neg_of_neg_of_neg_pi_lt h (by linarith [hx.1, pi_pos])) h
    · exact mul_pos (sin_pos_of_pos_of_lt_pi h (by linarith [hx.2, pi_pos])) h
  have hyy (hy0 : y ≠ 0) : 0 < exp t * sinh y * y := by
    rw [mul_assoc]
    refine mul_pos (exp_pos _) ?_
    rcases lt_or_gt_of_ne hy0 with h|h
    · exact mul_pos_of_neg_of_neg (sinh_neg_iff.mpr h) h
    · exact mul_pos (sinh_pos_iff.mpr h) h
  by_cases hx0 : x = 0
  · by_cases hy0 : y = 0
    · simp [hx0, hy0] at he
      linarith
    simpa [hx0] using hyy hy0
  by_cases hy0 : y = 0
  · simpa [hy0] using hxx hx0
  exact add_pos (hxx hx0) (hyy hy0)

private theorem oval_increasing {t c s r R : ℝ} (h : s ^ 2 + c ^ 2 = 1)
    (hr : 0 ≤ r) (hlt : r < R) (hR : |R * c| ≤ π / 2) :
    oval t (r * c) (r * s) < oval t (R * c) (R * s) := by
  have hR0 := hr.trans hlt.le
  have hC : |r * c| ≤ |R * c| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hR0]
    exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
  have hS : |r * s| ≤ |R * s| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hR0]
    exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
  unfold oval
  by_cases hc : c = 0
  · have hs : s ≠ 0 := by intro hs; simp [hc, hs] at h
    have hS' : |r * s| < |R * s| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hR0]
      exact mul_lt_mul_of_pos_right hlt (abs_pos.mpr hs)
    simp only [hc, mul_zero]
    linarith [mul_lt_mul_of_pos_left (cosh_lt_cosh.mpr hS') (exp_pos t)]
  have hC' : |r * c| < |R * c| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hR0]
    exact mul_lt_mul_of_pos_right hlt (abs_pos.mpr hc)
  have HC := strictAntiOn_cos (show |r * c| ∈ Icc 0 π from
    ⟨abs_nonneg _, by linarith [pi_pos]⟩) (show |R * c| ∈ Icc 0 π from
    ⟨abs_nonneg _, by linarith [pi_pos]⟩) hC'
  rw [cos_abs, cos_abs] at HC
  linarith [mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr hS) (exp_pos t).le]

theorem oval_ray (t : ℝ) (ht : t < 0) (θ : ℝ) : ∃! r, Ray oval strip t θ r := by
  let f := fun u => oval t (u * cos θ) (u * sin θ)
  have h0 : f 0 < 0 := by simpa [f, oval, sub_neg] using exp_lt_one_iff.mpr ht
  have hT : ∃ T : ℝ, 0 < T ∧ 0 ≤ f T ∧ |T * cos θ| ≤ π / 2 := by
    by_cases hc : cos θ = 0
    · have hs : |sin θ| = 1 := by
        have h := sin_sq_add_cos_sq θ
        rw [← sqrt_sq_eq_abs]
        rw [hc, zero_pow (by decide : 2 ≠ 0), add_zero] at h
        rw [h, Real.sqrt_one]
      have hp : 1 < exp (-t) := one_lt_exp_iff.mpr (by linarith)
      let T := arcosh (exp (-t))
      have ht' : 0 < T := arcosh_pos hp
      refine ⟨T, ht', ?_, by rw [hc, mul_zero, abs_zero]; positivity⟩
      have hy : cosh (T * sin θ) = exp (-t) := by
        rw [← cosh_abs, abs_mul, hs, mul_one, abs_of_pos ht']
        exact cosh_arcosh hp.le
      simp only [f, oval, hy, hc, mul_zero, cos_zero, ← exp_add, add_neg_cancel, exp_zero]
      exact le_of_eq (sub_self _).symm
    let T := π / 2 / |cos θ|
    have hp : 0 < T := by unfold T; positivity
    have hT' : |T * cos θ| = π / 2 := by
      rw [abs_mul, abs_of_pos hp]
      exact div_mul_cancel₀ _ (abs_ne_zero.mpr hc)
    refine ⟨T, hp, ?_, hT'.le⟩
    unfold f oval
    rw [← cos_abs (T * cos θ), hT', cos_pi_div_two, sub_zero]
    exact (mul_pos (exp_pos _) (cosh_pos _)).le
  obtain ⟨T, hT, hT0, hTc⟩ := hT
  have hc : Continuous f := by unfold f oval; fun_prop
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hT.le hc.continuousOn ⟨h0.le, hT0⟩
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by intro h; rw [← h] at hfr; linarith)
  have hrc : |r * cos θ| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos hr0]
    rw [abs_mul, abs_of_pos hT] at hTc
    exact (mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)).trans hTc
  have hrc' : |r * cos θ| < π / 2 := by
    apply lt_of_le_of_ne hrc
    intro he
    unfold f oval at hfr
    rw [← cos_abs (r * cos θ), he, cos_pi_div_two, sub_zero] at hfr
    exact (mul_pos (exp_pos _) (cosh_pos _)).ne' hfr
  refine ⟨r, ⟨hr0, abs_lt.mp hrc', hfr⟩, ?_⟩
  rintro R ⟨hR, hU, hF⟩
  rcases lt_trichotomy R r with h|h|h
  · exact False.elim ((oval_increasing (t := t) (sin_sq_add_cos_sq θ) hR.le h hrc).ne
      (hF.trans hfr.symm))
  · exact h
  · exact False.elim ((oval_increasing (t := t) (sin_sq_add_cos_sq θ) hr0.le h
      (abs_lt.mpr hU).le).ne (hfr.trans hF.symm))


theorem grad_positive {x y p q : ℝ} (hd : 0 < p * x + q * y) :
    0 < gradLength p q := by
  refine Real.sqrt_pos.mpr ?_
  by_contra! h
  have hp : p = 0 := by nlinarith [sq_nonneg q]
  have hq : q = 0 := by nlinarith [sq_nonneg p]
  simp [hp, hq] at hd

theorem levelSphereCurvature_pos (x y p q A B : ℝ) (hk : 0 < levelCurvature p q A B) :
    0 < levelSphereCurvature x y p q A B := by
  unfold levelSphereCurvature
  positivity

/-- Example 7.1. The inverse gnomonic images of the Angenent ovals solve (7.1). -/
theorem example_7_1 : ∃ R : Radius, Ancient oval ovalCurvature strip Eq71 R := by
  refine ancient_of_level isOpen_Ioo oval_ray (by intros; unfold polarLevel oval; fun_prop) ?_
  intro t ht x hx y hF
  have he := sub_eq_zero.mp hF
  have hd := oval_transverse ht hx he
  have hg := grad_positive hd
  have hc := cos_pos_of_mem_Ioo hx
  have hk := oval_planar_curvature ht he
  refine ⟨exp t * cosh y, sin x, exp t * sinh y, cos x, cos x,
    oval_first _ _ _, oval_second _ _ _ he, hd,
    levelSphereCurvature_pos _ _ _ _ _ _ (by rw [hk]; positivity), rfl, ?_⟩
  intro r hr v w hw
  apply curve_shortening hr
  rwa [hk, ← he]

def scale (t : ℝ) : ℝ := √(-4 * t / 3)

def ellipse : Level := fun t x y => x ^ 2 / 4 + 4 * y ^ 2 - scale t ^ 3

def ellipseCurvature : Level := fun _ x y =>
  levelSphereCurvature x y (x / 2) (8 * y) (1 / 2) 8

theorem scale_pos {t : ℝ} (ht : t < 0) : 0 < scale t := by
  unfold scale
  apply Real.sqrt_pos.mpr
  linarith

theorem scale_sq {t : ℝ} (ht : t < 0) : scale t ^ 2 = -4 * t / 3 :=
  sq_sqrt (by linarith)

theorem scale_cube_deriv {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun u => scale u ^ 3) (-2 * scale t) t := by
  have hd := (((hasDerivAt_id' t).const_mul (-4)).div_const (3 : ℝ)).sqrt (by linarith)
  have hp := scale_pos ht
  apply (hd.pow 3).congr_deriv
  change ((3 : ℕ) : ℝ) * scale t ^ (3 - 1 : ℕ) *
    (-4 * 1 / 3 / (2 * scale t)) = -2 * scale t
  norm_num
  field_simp
  ring

private theorem ellipse_first (t x y : ℝ) (ht : t < 0) :
    First ellipse t x y (2 * scale t) (x / 2) (8 * y) := by
  intro T X Y u i j l ht' hx hy dT dX dY
  have h := (scale_cube_deriv (show T u < 0 by rwa [ht'])).comp u dT
  apply ((((dX.pow 2).div_const 4).add ((dY.pow 2).const_mul 4)).sub h).congr_deriv
  rw [ht', hx, hy]
  ring

private theorem ellipse_second (t x y : ℝ) :
    Second ellipse t x y (x / 2) (8 * y) (1 / 2) 8 := by
  intro X Y u i j l m hx hy hX hY dX dY ddX ddY
  have d := ((dX.fun_mul ddX).div_const 2).add ((dY.fun_mul ddY).const_mul 8)
  apply (d.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [hX, hY] with z hXz hYz
    have e := ((((hXz.hasDerivAt.pow 2).div_const 4).add
      ((hYz.hasDerivAt.pow 2).const_mul 4)).sub_const (scale t ^ 3)).deriv
    change deriv (fun z => ((fun i => (X ^ 2) i / 4) + (fun i => 4 * (Y ^ 2) i)) z -
      scale t ^ 3) z = _
    rw [e, Pi.add_apply]
    ring
  rw [hx, hy, dX.deriv, dY.deriv]
  ring

theorem ellipse_planar_curvature {t x y : ℝ} (h : ellipse t x y = 0) :
    levelCurvature (x / 2) (8 * y) (1 / 2) 8 =
      (2 * scale t / gradLength (x / 2) (8 * y)) ^ 3 := by
  unfold ellipse at h
  unfold levelCurvature
  rw [div_pow (2 * scale t)]
  congr 1
  linear_combination 8 * h

theorem ellipse_ray (t : ℝ) (ht : t < 0) (θ : ℝ) : ∃! r, Ray ellipse univ t θ r := by
  let C := cos θ ^ 2 / 4 + 4 * sin θ ^ 2
  have hC : 0 < C := by
    unfold C
    nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (sin θ)]
  have hs := scale_pos ht
  let r := √(scale t ^ 3 / C)
  have hr : 0 < r := by unfold r; positivity
  have he : r ^ 2 * C = scale t ^ 3 := by
    rw [show r ^ 2 = scale t ^ 3 / C from sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hC.ne'
  unfold C at he
  refine ⟨r, ⟨hr, mem_univ _, ?_⟩, ?_⟩
  · unfold ellipse
    linear_combination he
  rintro R ⟨hR, _, hF⟩
  unfold ellipse at hF
  have hsq : R ^ 2 = r ^ 2 := by
    apply mul_right_cancel₀ hC.ne'
    unfold C
    linear_combination hF - he
  nlinarith

/-- Example 7.2. The inverse gnomonic images of the ellipses solve (7.2). -/
theorem example_7_2 : ∃ R : Radius, Ancient ellipse ellipseCurvature univ Eq72 R := by
  refine ancient_of_level isOpen_univ ellipse_ray ?_ ?_
  · intro t ht θ r
    unfold polarLevel ellipse scale
    fun_prop (disch := simp; linarith)
  intro t ht x _ y hF
  have hs := scale_pos ht
  have hd : 0 < (x / 2) * x + (8 * y) * y := by
    unfold ellipse at hF
    linarith [pow_pos hs 3]
  have hg := grad_positive hd
  have hk := ellipse_planar_curvature hF
  have hp : 0 < levelCurvature (x / 2) (8 * y) (1 / 2) 8 := by rw [hk]; positivity
  refine ⟨2 * scale t, x / 2, 8 * y, 1 / 2, 8, ellipse_first _ _ _ ht,
    ellipse_second _ _ _, hd, levelSphereCurvature_pos _ _ _ _ _ _ hp, rfl, ?_⟩
  intro r hr v w hw
  apply affine_normal hr hp.le
  rwa [hk, cubeRoot_cube (by positivity)]

end AncientSphere.Examples

