module

public import AncientSphere.ExamplesBlowup

/-!
# The scalar equations of the non-geometric examples

We express (7.1) and (7.2) in the angular and time derivatives of ρ and tan ρ.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace AncientSphere.Examples

variable {r v w k : ℝ}

/-- The computation on p. 74, from (7.1) to the planar equation and back. -/
theorem curve_shortening_iff (hr : 0 < r) :
    Eq71 r v w (sphereCurvature r v k) ↔ w = -k * planeLength r v / r := by
  refine ⟨fun h => ?_, curve_shortening hr⟩
  have ha := plane_pos hr v
  have hb := sphere_pos hr v
  have hc : 0 < √(1 + r ^ 2) := by positivity
  calc
    w = (1 + r ^ 2) * (w / (1 + r ^ 2)) := by field_simp
    _ = (1 + r ^ 2) * (-(ratio r v ^ 3 * k) * sphereLength r v / sin (arctan r) *
        (sphereLength r v ^ 2 / planeLength r v ^ 2)) := by rw [h, sphereCurvature]
    _ = -k * planeLength r v / r := by
      unfold ratio
      rw [sin_arctan]
      field_simp
      simp [Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)]

def ρ (R : Radius) (t θ : ℝ) : ℝ := arctan (R (t, θ))

def sphericalElement (R : Radius) (t θ : ℝ) : ℝ :=
  √(sin (ρ R t θ) ^ 2 + deriv (ρ R t) θ ^ 2)

def planarElement (R : Radius) (t θ : ℝ) : ℝ :=
  √(tan (ρ R t θ) ^ 2 + deriv (fun u => tan (ρ R t u)) θ ^ 2)


theorem sphericalElement_eq {R : Radius} {t θ : ℝ} (hd : ContDiffAt ℝ ∞ R (t, θ)) :
    sphericalElement R t θ = sphereLength (R (t, θ)) (deriv (fun u => R (t, u)) θ) := by
  have hf : ContDiffAt ℝ ∞ (fun u => R (t, u)) θ := hd.comp θ
    (contDiffAt_const.prodMk contDiffAt_id)
  have he := (change_radius (hf.differentiableAt (by simp)).hasDerivAt).1.deriv
  unfold sphericalElement ρ sphereLength
  rw [he]

theorem planarElement_eq (R : Radius) (t θ : ℝ) :
    planarElement R t θ = planeLength (R (t, θ)) (deriv (fun u => R (t, u)) θ) := by
  simp only [planarElement, ρ, tan_arctan, planeLength]

/-- Equation (7.1) with the time derivative of ρ. -/
theorem equation_7_1 {R : Radius} (h : Ancient oval ovalCurvature strip Eq71 R)
    {t : ℝ} (ht : t < 0) (θ : ℝ) :
    deriv (fun s => ρ R s θ) t = -graphCurvature (fun u => R (t, u)) θ *
      sphericalElement R t θ / sin (ρ R t θ) *
      (sphericalElement R t θ ^ 2 / planarElement R t θ ^ 2) := by
  obtain ⟨_,hd,hsol,_,_⟩ := h t ht θ
  have htime : ContDiffAt ℝ ∞ (fun s => R (s, θ)) t := hd.comp t
    (contDiffAt_id.prodMk contDiffAt_const)
  rw [sphericalElement_eq hd, planarElement_eq]
  unfold ρ
  rw [(change_radius (htime.differentiableAt (by simp)).hasDerivAt).1.deriv]
  exact hsol

/-- Equation (7.2) with the time derivative of tan ρ. -/
theorem equation_7_2 {R : Radius} (h : Ancient ellipse ellipseCurvature univ Eq72 R)
    {t : ℝ} (ht : t < 0) (θ : ℝ) :
    deriv (fun s => tan (ρ R s θ)) t =
      -(graphCurvature (fun u => R (t, u)) θ ^ (1 / 3 : ℝ)) *
      sphericalElement R t θ / sin (ρ R t θ) := by
  obtain ⟨_,hd,hsol,_,_⟩ := h t ht θ
  rw [sphericalElement_eq hd]
  simp only [ρ, tan_arctan]
  exact hsol


/-- Right-hand side of (7.1) with spherical second derivative b. -/
def scalar71 (r v b : ℝ) : ℝ :=
  -polarCurvature (arctan r) (v / (1 + r ^ 2)) b *
    sphereLength r v / sin (arctan r) * (sphereLength r v ^ 2 / planeLength r v ^ 2)

/-- The coefficient of the highest derivative in (7.1) is positive. -/
theorem parabolic_7_1 (hr : 0 < r) (v b : ℝ) :
    HasDerivAt (scalar71 r v) (1 / planeLength r v ^ 2) b ∧
    0 < 1 / planeLength r v ^ 2 := by
  have ha := plane_pos hr v
  have hs : 0 < sin (arctan r) := by rw [sin_arctan]; positivity
  have hb := sphere_pos hr v
  let c := 2 * (v / (1 + r ^ 2)) ^ 2 * cos (arctan r)
  let d := cos (arctan r) * sin (arctan r) ^ 2
  have dh := (((((((hasDerivAt_id' b).neg.mul_const (sin (arctan r))).add_const c
    ).add_const d).div_const (sphereLength r v ^ 3)).neg.mul_const (sphereLength r v)
    ).div_const (sin (arctan r))).mul_const (sphereLength r v ^ 2 / planeLength r v ^ 2)
  exact ⟨dh.congr_deriv (by field_simp), by positivity⟩


/-- A speed depending only on the curvature has this polar evolution law. -/
def Isotropic (E : Equation) : Prop :=
  ∃ F : ℝ → ℝ, ∀ r : ℝ, 0 < r → ∀ v w a : ℝ,
    let κ := sphereCurvature r v (planeCurvature r v a)
    0 < κ → E r v w κ →
    w / (1 + r ^ 2) = -F κ * sphereLength r v / sin (arctan r)

private theorem flat_slope (hr : 0 < r) :
    sphereCurvature r 0 (planeCurvature r 0 (r - r ^ 2)) = 1 ∧
    Eq71 r 0 (-1) 1 ∧ Eq72 r 0 (-1) 1 := by
  have ha : planeLength r 0 = r := by simp [planeLength, sqrt_sq hr.le]
  have hk : planeCurvature r 0 (r - r ^ 2) = 1 := by
    unfold planeCurvature
    rw [ha]
    field_simp
    ring
  have hs : ratio r 0 = 1 := by
    apply (sq_eq_sq₀ (ratio_pos hr 0).le zero_le_one).mp
    rw [ratio_support hr, support, ha]
    field_simp
  have hK : sphereCurvature r 0 1 = 1 := by simp [sphereCurvature, hs]
  refine ⟨by rwa [hk], ?_, ?_⟩
  · have h : Eq71 r 0 (-1) (sphereCurvature r 0 1) :=
      curve_shortening hr (by rw [ha]; field_simp)
    rwa [hK] at h
  · have h : Eq72 r 0 (-1) (sphereCurvature r 0 1) :=
      affine_normal hr zero_le_one (by rw [ha, Real.one_rpow]; field_simp)
    rwa [hK] at h

/-- At fixed curvature and zero slope the normal speed still depends on the
radius. In particular neither of the two equations is geometric. -/
theorem non_geometric : ¬ Isotropic Eq71 ∧ ¬ Isotropic Eq72 := by
  have aux (E : Equation) (h : ∀ r : ℝ, 0 < r → E r 0 (-1) 1) : ¬ Isotropic E := by
    rintro ⟨F,hF⟩
    have hh (r : ℝ) (hr : 0 < r) : -1 / (1 + r ^ 2) = -F 1 := by
      have he := hF r hr 0 (-1) (r - r ^ 2)
      dsimp only at he
      rw [(flat_slope hr).1] at he
      have hs : 0 < sin (arctan r) := by rw [sin_arctan]; positivity
      have hB : sphereLength r 0 = sin (arctan r) := by simp [sphereLength, sqrt_sq hs.le]
      rw [he zero_lt_one (h r hr), hB]
      field_simp
    have h₁ := hh 1 zero_lt_one
    have h₂ := hh 2 (by norm_num)
    norm_num at h₁ h₂
    linarith
  exact ⟨aux Eq71 fun _ hr => (flat_slope hr).2.1, aux Eq72 fun _ hr => (flat_slope hr).2.2⟩


theorem periodic_of_unique {F κ : Level} {U : Set ℝ} {E : Equation} {R : Radius}
    (h : Ancient F κ U E R)
    (hu : ∀ t, t < 0 → ∀ θ, ∃! r, Ray F U t θ r) {t : ℝ} (ht : t < 0) :
    Function.Periodic (ρ R t) (2 * π) := by
  intro θ
  have he := (h _ ht (θ + 2 * π)).1
  unfold Ray at he
  rw [cos_add_two_pi, sin_add_two_pi] at he
  exact congrArg arctan ((hu t ht θ).unique he (h t ht θ).1)

/-- The non-round ancient solution in Example 7.1, with its backward limit
and curvature blow-up. -/
theorem example_7_1_full :
    ∃ R : Radius, Ancient oval ovalCurvature strip Eq71 R ∧
      (∀ t : ℝ, t < 0 → Function.Periodic (ρ R t) (2 * π) ∧
        sphericalConvex (body oval strip t) ∧ ¬ IsRound oval strip t) ∧
      backward oval strip = lune ∧ UnboundedAt R (0, 1, 0) ∧ UnboundedAt R (0, -1, 0) := by
  obtain ⟨R,hR⟩ := example_7_1
  exact ⟨R,hR, fun t ht => ⟨periodic_of_unique hR oval_ray ht, oval_convex t,
    oval_nonround ht⟩, oval_limit, antipodal_blowup hR⟩

/-- The non-round ancient solution in Example 7.2, with uniform convergence
of its projected curves to the equator. -/
theorem example_7_2_full :
    ∃ R : Radius, Ancient ellipse ellipseCurvature univ Eq72 R ∧
      (∀ t : ℝ, t < 0 → Function.Periodic (ρ R t) (2 * π) ∧
        sphericalConvex (body ellipse univ t) ∧ ¬ IsRound ellipse univ t) ∧
      backward ellipse univ = hemisphere ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atBot, ∀ θ : ℝ,
        0 < (graphPoint R t θ).2.2 ∧ (graphPoint R t θ).2.2 < ε := by
  obtain ⟨R,hR⟩ := example_7_2
  refine ⟨R,hR, fun t ht => ⟨periodic_of_unique hR ellipse_ray ht,
    ellipse_convex t, ellipse_nonround ht⟩, ellipse_limit, ?_⟩
  intro ε hε
  filter_upwards [eventually_lt_atBot (0 : ℝ), ellipse_equator ε hε] with t ht he
  exact fun θ => he _ _ (hR t ht θ).1.2.2

end AncientSphere.Examples

