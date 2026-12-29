module

public import AncientSphere.ExamplesGeometry

/-!
# Curvature blow-up in Example 7.1

On the Angenent oval take `cos x = 1/u`, `y = ±u` and `t = −log (u cosh u)`.
The projected points approach the two vertices of the lune. The planar support
function stays bounded there, while the length of the position vector diverges.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace AncientSphere.Examples

private theorem to_polar {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    ∃ r : ℝ, 0 < r ∧ ∃ θ : ℝ, r * cos θ = x ∧ r * sin θ = y := by
  let r := √(x ^ 2 + y ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have he : r ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt h.le
  let θ := arccos (x / r)
  have h₁ : -1 ≤ x / r := (le_div_iff₀ hr).mpr (by nlinarith [sq_nonneg y])
  have h₂ : x / r ≤ 1 := (div_le_iff₀ hr).mpr (by nlinarith [sq_nonneg y])
  have hc : r * cos θ = x := by rw [show cos θ = _ from cos_arccos h₁ h₂]; field_simp
  have hs : r * sin θ = |y| := by
    have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
    apply (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp
    rw [sq_abs]
    have hq : (r * sin θ) ^ 2 + (r * cos θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * sin_sq_add_cos_sq θ
    rw [hc, he] at hq
    linarith
  refine ⟨r, hr, ?_⟩
  rcases le_total 0 y with hy|hy
  · exact ⟨θ, hc, by rwa [abs_of_nonneg hy] at hs⟩
  · exact ⟨-θ, by rwa [cos_neg], by rw [sin_neg, mul_neg, hs, abs_of_nonpos hy, neg_neg]⟩

theorem on_oval_graph {t x y : ℝ} {R : Radius}
    (hR : Ancient oval ovalCurvature strip Eq71 R) (ht : t < 0)
    (hx : x ∈ strip) (he : oval t x y = 0) :
    ∃ θ : ℝ, R (t, θ) * cos θ = x ∧ R (t, θ) * sin θ = y ∧
      graphCurvature (fun u => R (t, u)) θ = ovalCurvature t x y := by
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    by_contra! h
    have hx0 : x = 0 := by nlinarith [sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x]
    simp [oval, hx0, hy0] at he
    linarith [exp_lt_one_iff.mpr ht]
  obtain ⟨r, hr, θ, hcos, hsin⟩ := to_polar hxy
  have h := hR _ ht θ
  have hEq : R (t, θ) = r := (oval_ray _ ht θ).unique h.1
    ⟨hr, hcos.symm ▸ hx, by rw [hcos, hsin, he]⟩
  refine ⟨θ, by rwa [hEq], by rwa [hEq], ?_⟩
  rw [h.2.2.2.2, hEq, hcos, hsin]

def tipTime (u : ℝ) : ℝ := -log (u * cosh u)

def tipX (u : ℝ) : ℝ := arccos (1 / u)


private theorem tip_point {u : ℝ} (hu : 2 ≤ u) :
    tipTime u < 0 ∧ tipX u ∈ strip ∧ oval (tipTime u) (tipX u) u = 0 ∧
      cos (tipX u) = 1 / u := by
  have hp : 0 < u := by linarith
  have he : 1 < u * cosh u := by nlinarith [one_le_cosh u]
  have hs : 1 / u ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hc : cos (tipX u) = 1 / u := cos_arccos (by linarith [one_div_pos.mpr hp]) hs
  refine ⟨neg_neg_of_pos (log_pos he),
    ⟨by linarith [arccos_nonneg (1 / u), pi_pos, show tipX u = arccos (1 / u) from rfl],
     arccos_lt_pi_div_two.mpr (by positivity)⟩, ?_, hc⟩
  have hcp := cosh_pos u
  unfold oval tipTime
  rw [hc, exp_neg, exp_log (by positivity)]
  field_simp
  ring

private theorem gradient_bounds {u : ℝ} (hu : 2 ≤ u) :
    1 / 2 ≤ gradLength (sin (tipX u)) (exp (tipTime u) * sinh u) ∧
    gradLength (sin (tipX u)) (exp (tipTime u) * sinh u) ≤ 1 := by
  obtain ⟨_, _, he, hc⟩ := tip_point hu
  have heq : exp (tipTime u) * cosh u = cos (tipX u) := sub_eq_zero.mp he
  have hg := oval_grad heq
  have hp := exp_pos (tipTime u)
  have h1 : exp (tipTime u) ≤ 1 / 2 := by
    have H : 1 / u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hu
    rw [hc] at heq
    nlinarith [one_le_cosh u]
  have h0 : 0 ≤ gradLength (sin (tipX u)) (exp (tipTime u) * sinh u) := sqrt_nonneg _
  constructor <;> nlinarith [sq_nonneg (exp (tipTime u))]


private theorem support_bound {u : ℝ} (hu : 2 ≤ u) :
    let x := tipX u
    let q := exp (tipTime u) * sinh u
    0 ≤ (sin x * x + q * u) / gradLength (sin x) q ∧
    (sin x * x + q * u) / gradLength (sin x) q ≤ 6 := by
  obtain ⟨_, hx, he, hc⟩ := tip_point hu
  obtain ⟨hg, _⟩ := gradient_bounds hu
  have hp : 0 < u := by linarith
  have heq : exp (tipTime u) * cosh u = cos (tipX u) := sub_eq_zero.mp he
  have h0 : 0 ≤ tipX u := arccos_nonneg _
  have hx2 : tipX u ≤ 2 := by linarith [hx.2, pi_lt_four]
  have hs : 0 ≤ sin (tipX u) := sin_nonneg_of_nonneg_of_le_pi h0 (arccos_le_pi _)
  have hc' : exp (tipTime u) * sinh u * u ≤ 1 := by
    calc
      _ ≤ exp (tipTime u) * cosh u * u := by
        gcongr; exact (sinh_lt_cosh u).le
      _ = 1 := by rw [heq, hc]; field_simp
  have hgt : 0 < gradLength (sin (tipX u)) (exp (tipTime u) * sinh u) := by linarith
  have hu' := sinh_pos_iff.mpr hp
  dsimp only
  constructor
  · positivity
  · rw [div_le_iff₀ hgt]
    linarith [mul_le_mul_of_nonneg_right (sin_le_one (tipX u)) h0]


theorem oval_curvature_growth {u : ℝ} (hu : 2 ≤ u) :
    u ^ 2 / 343 ≤ ovalCurvature (tipTime u) (tipX u) u := by
  obtain ⟨ht, _, he, hc⟩ := tip_point hu
  obtain ⟨hg, hg'⟩ := gradient_bounds hu
  obtain ⟨hs, hs'⟩ := support_bound hu
  let x := tipX u
  let p := sin x
  let q := exp (tipTime u) * sinh u
  let H := (p * x + q * u) / gradLength p q
  have hp : 0 < u := by linarith
  have heq : exp (tipTime u) * cosh u = cos x := sub_eq_zero.mp he
  have hH : 1 + H ^ 2 ≤ 49 := by
    change 0 ≤ H at hs
    change H ≤ 6 at hs'
    nlinarith
  have hK : 1 / u ≤ levelCurvature p q (cos x) (cos x) := by
    have hgt : 0 < gradLength p q := by unfold p q x; linarith
    have hgt' : gradLength p q ≤ 1 := hg'
    rw [show levelCurvature p q (cos x) (cos x) = cos x / gradLength p q from
      oval_planar_curvature ht heq, show cos x = 1 / u from hc, le_div_iff₀ hgt]
    exact mul_le_of_le_one_right (by positivity) hgt'
  have hr : u / 7 ≤ √((1 + (x ^ 2 + u ^ 2)) / (1 + H ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hH (sq_nonneg u), sq_nonneg x]
  calc
    _ = (u / 7) ^ 3 * (1 / u) := by field_simp; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hr 3)
      hK (by positivity) (by positivity)


private theorem tip_time_limit : Tendsto tipTime atTop atBot := by
  apply tendsto_neg_atTop_atBot.comp
  apply tendsto_log_atTop.comp
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  exact le_mul_of_one_le_right hu (one_le_cosh u)

theorem tip_point_limit :
    Tendsto (fun u => gnomonic (tipX u) u) atTop (𝓝 (0, 1, 0)) := by
  let L := fun u => √((1 / u) ^ 2 + ((tipX u / u) ^ 2 + 1))
  have hi : Tendsto (fun u : ℝ => 1 / u) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hx : Tendsto tipX atTop (𝓝 (arccos 0)) := continuous_arccos.continuousAt.tendsto.comp hi
  have hh : Tendsto (fun u => tipX u / u) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hx.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hl : Tendsto L atTop (𝓝 1) := by
    simpa [L] using ((hi.pow 2).add ((hh.pow 2).add_const 1)).sqrt
  have hz : Tendsto (fun u => (tipX u / u / L u, 1 / L u, 1 / u / L u)) atTop (𝓝 (0, 1, 0)) := by
    simpa using (hh.div hl one_ne_zero).prodMk_nhds
      (((tendsto_const_nhds (x := (1 : ℝ))).div hl one_ne_zero).prodMk_nhds
        (hi.div hl one_ne_zero))
  apply hz.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have he : L u = √(1 + (tipX u ^ 2 + u ^ 2)) / u := by
    unfold L
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      div_pow (√(1 + (tipX u ^ 2 + u ^ 2))), sq_sqrt (by positivity)]
    field_simp
  simp only [gnomonic, he, Prod.mk.injEq]
  constructor
  · field_simp
  constructor <;> field_simp


def graphPoint (R : Radius) (t θ : ℝ) : Point :=
  gnomonic (R (t, θ) * cos θ) (R (t, θ) * sin θ)

def UnboundedAt (R : Radius) (p : Point) : Prop :=
  ∀ U ∈ 𝓝 p, ∀ T C : ℝ, ∃ t : ℝ, t < 0 ∧ t < T ∧ ∃ θ : ℝ,
    graphPoint R t θ ∈ U ∧ C < graphCurvature (fun u => R (t, u)) θ

private theorem blowup_at {R : Radius} (hR : Ancient oval ovalCurvature strip Eq71 R)
    {p : Point} {Y : ℝ → ℝ} (hY : ∀ u, Y u = u ∨ Y u = -u)
    (hlim : Tendsto (fun u => gnomonic (tipX u) (Y u)) atTop (𝓝 p)) :
    UnboundedAt R p := by
  intro U hU T C
  have ht := tip_time_limit.eventually_lt_atBot T
  have hc : Tendsto (fun u : ℝ => u ^ 2 / 343) atTop atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).atTop_mul_const
        (show 0 < (343 : ℝ)⁻¹ by positivity)
  obtain ⟨u, hUu, hTu, hCu, hu⟩ := ((hlim.eventually hU).and
    (ht.and ((hc.eventually_gt_atTop C).and (eventually_ge_atTop 2)))).exists
  obtain ⟨ht0, hx, he, _⟩ := tip_point hu
  have he' : oval (tipTime u) (tipX u) (Y u) = 0 := by
    rcases hY u with h|h
    · rwa [h]
    · simpa only [oval, h, cosh_neg] using he

  have hk : ovalCurvature (tipTime u) (tipX u) (Y u) =
      ovalCurvature (tipTime u) (tipX u) u := by
    rcases hY u with h|h
    · rw [h]
    · simp [ovalCurvature, levelSphereCurvature, levelCurvature, gradLength, h]
  obtain ⟨θ, h₁, h₂, hκ⟩ := on_oval_graph hR ht0 hx he'
  refine ⟨tipTime u, ht0, hTu, θ, ?_, ?_⟩
  · unfold graphPoint
    rwa [h₁, h₂]
  · rw [hκ, hk]
    exact lt_of_lt_of_le hCu (oval_curvature_growth hu)

/-- Both vertices of the limiting lune have unbounded curvature in every neighborhood. -/
theorem antipodal_blowup {R : Radius} (hR : Ancient oval ovalCurvature strip Eq71 R) :
    UnboundedAt R (0, 1, 0) ∧ UnboundedAt R (0, -1, 0) := by
  refine ⟨blowup_at hR (Y := id) (fun _ => Or.inl rfl) tip_point_limit,
    blowup_at hR (Y := Neg.neg) (fun _ => Or.inr rfl) ?_⟩
  let f := fun z : Point => (z.1, -z.2.1, z.2.2)
  have hc : Continuous f := by unfold f; fun_prop
  have he := (hc.tendsto (0, 1, 0)).comp tip_point_limit
  simpa [f, Function.comp_def, gnomonic, neg_div] using he

end AncientSphere.Examples

