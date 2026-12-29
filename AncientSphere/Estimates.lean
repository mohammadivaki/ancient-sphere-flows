module

public import AncientSphere.Motion

/-!
# Uniform graph estimates of Lemma 5.2(2)

A positive lower bound for the scalar product of the pole and every inward
normal bounds the slope factor and keeps each graph away from both poles.
We then solve (2.4) for the Hessian along each great circle.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e x m v : E} {r g p b ε H : ℝ} {u : E → ℝ}

/-- The metric comparison and the uniform bound on the slope factor. -/
theorem slope_bounds (hε : 0 < ε) (hr : r ∈ Ioo (0:ℝ) π) (hg : 0 ≤ g)
    (hz : ⟪arc e x r,m⟫ = 0) (hp : ε ≤ ⟪e,m⟫)
    (hc : ⟪meridian e x r,m⟫ = -1 / slopeFactor r g) :
    ε ≤ sin r ∧ 1 ≤ slopeFactor r g ∧ slopeFactor r g ≤ ε⁻¹ := by
  have hs := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hv := factor_one hs hg
  have hv' := zero_lt_one.trans_le hv
  rw [(pole_components hz).1,hc,← mul_div_assoc,neg_mul_neg,mul_one] at hp
  have h := (le_div_iff₀ hv').mp hp
  refine ⟨le_trans ?_ h,hv,?_⟩
  · simpa using mul_le_mul_of_nonneg_left hv hε.le
  · rw [← one_div,le_div_iff₀ hε,mul_comm]
    exact h.trans (sin_le_one _)

/-- Bound on the metric-adjusted gradient. -/
theorem gradient_sq_bound (hr : r ∈ Ioo (0:ℝ) π) (hg : 0 ≤ g)
    (hv : slopeFactor r g ≤ ε⁻¹) : g ≤ (ε⁻¹)^2 := by
  have hs := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hpos := zero_lt_one.trans_le ((factor_one hs hg).trans hv)
  rw [slopeFactor, div_le_iff₀ hs] at hv
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) (hv.trans
    (mul_le_of_le_one_right hpos.le (sin_le_one r))) 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith [sq_nonneg (sin r)]

/-- Bound on the first derivative in any round unit tangent direction. -/
theorem gradient_bound (hr : r ∈ Ioo (0:ℝ) π) (hg : 0 ≤ g)
    (hm : ‖m‖ = 1) (hv : direction e x v) (hv' : slopeFactor r g ≤ ε⁻¹)
    (hc : ⟪meridian e x r,m⟫ = -1 / slopeFactor r g)
    (ht : p * ⟪meridian e x r,m⟫ + sin r * ⟪v,m⟫ = 0) :
    |p| ≤ ε⁻¹ := by
  have hs := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hpos := zero_lt_one.trans_le (factor_one hs hg)
  have he : p = sin r * ⟪v,m⟫ * slopeFactor r g := by
    rw [hc] at ht
    field_simp at ht
    linarith
  have hab := abs_real_inner_le_norm v m
  rw [hv.1.1,hm,mul_one] at hab
  rw [he,abs_mul,abs_mul, abs_of_pos hs,abs_of_pos hpos]
  exact (mul_le_of_le_one_left hpos.le
    ((mul_le_of_le_one_right hs.le hab).trans (sin_le_one _))).trans hv'

/-- The constant in the directional second derivative estimate. -/
def hessianBound (ε H : ℝ) : ℝ := ((2 + H) * ε⁻¹) * (1 + (ε⁻¹)^2)

/-- Solve the Rayleigh form of (2.4) for the directional Hessian. -/
theorem hessian_bound (hε : 0 < ε) (hr : r ∈ Ioo (0:ℝ) π) (hg : 0 ≤ g)
    (hs : ε ≤ sin r) (hv : slopeFactor r g ≤ ε⁻¹) (hp : |p| ≤ ε⁻¹)
    (hQ : quotient r g p b ∈ Icc 0 H) : |b| ≤ hessianBound ε H := by
  let Q := quotient r g p b
  let G := sin r ^ 2 + p ^ 2
  have hH : 0 ≤ H := hQ.1.trans hQ.2
  have hsin := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hfac := zero_lt_one.trans_le (factor_one hsin hg)
  have hcot : |cot r| ≤ ε⁻¹ := by
    rw [cot_eq_cos_div_sin,abs_div,abs_of_pos hsin,← one_div]
    exact div_le_div₀ zero_le_one (abs_cos_le_one _) hε hs
  have hG : G ≤ 1 + (ε⁻¹)^2 := by
    have h1 := pow_le_pow_left₀ hsin.le (sin_le_one r) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at h2
    simpa [G] using add_le_add h1 h2
  have hG₀ : 0 ≤ G := by unfold G; positivity
  have heq : b = cot r * (sin r ^ 2 + 2*p^2) - Q * slopeFactor r g * G := by
    have ha := (div_eq_iff (denom_pos p hsin hg).ne').mp (show quotient r g p b = Q from rfl)
    rw [denom] at ha
    unfold G
    linarith
  have hG' : sin r ^ 2 + 2*p^2 ≤ 2 * G := by unfold G; linarith [sq_nonneg (sin r)]
  have he : 0 ≤ ε⁻¹ := by positivity
  have ht := mul_le_mul hcot hG' (by positivity) he
  have hQ' : 0 ≤ Q := hQ.1
  have hq : Q * slopeFactor r g * G ≤ H * ε⁻¹ * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul hQ.2 hv hfac.le hH) hG₀
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ sin r ^ 2 + 2*p^2 by positivity),
    abs_of_nonneg (show 0 ≤ Q * slopeFactor r g * G by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hG (show 0 ≤ (2 + H) * ε⁻¹ by positivity))
  linarith


/-- Lemma 5.2(2), at an arbitrary point of a polar graph. Applying this
estimate on each earlier slice uses the same ε and H throughout. -/
theorem estimate (hε : 0 < ε) (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hv : direction e x v) (hr : u x ∈ Ioo (0:ℝ) π)
    (hm : ‖m‖ = 1)
    (hs : ∀ z ∈ equator e, 0 ≤ ⟪arc e z (u z),m⟫)
    (hz : ⟪arc e x (u x),m⟫ = 0)
    (hp : ε ≤ ⟪e,m⟫)
    (hgrad : g = ⨆ w : {w // direction e x w}, (grad u x w.val) ^ 2)
    (hd : ∀ w, direction e x w → DifferentiableAt ℝ (along u x w) 0)
    (hQ : normalCurvature u x g v ∈ Icc 0 H) :
    ε ≤ sin (u x) ∧ 1 ≤ slopeFactor (u x) g ∧ slopeFactor (u x) g ≤ ε⁻¹ ∧
    g ≤ (ε⁻¹)^2 ∧ |grad u x v| ≤ ε⁻¹ ∧ |hess u x v| ≤ hessianBound ε H := by
  have hg : 0 ≤ g := by rw [hgrad]; exact Real.iSup_nonneg (fun _ => sq_nonneg _)
  have hc := normal_component he hx hr hm hs hz (hε.trans_le hp) ⟨v,hv⟩ hgrad hd
  have ht := spatial_contact hx hs hz hv (hd v hv)
  obtain ⟨h₁,h₂,h₃⟩ := slope_bounds hε hr hg hz hp hc
  have h₄ := gradient_sq_bound hr hg h₃
  have h₅ := gradient_bound hr hg hm hv h₃ hc ht
  exact ⟨h₁,h₂,h₃,h₄,h₅,hessian_bound hε hr hg h₁ h₃ h₅ hQ⟩

end AncientSphere.Graph


namespace AncientSphere.Nested

open AncientSphere.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {M : ℝ → Set (E × E)} {K : ℝ → Set E}
  {e : E} {t₀ ε H : ℝ} {u : ℝ → E → ℝ} {g : ℝ → E → ℝ}

/-- The uniform estimate on the whole past interval. The fixed pole's margin
on the final slice works for every earlier time by inclusion of the bodies. -/
theorem lemma_5_2_ii (h : Nested J K M) (ht₀ : t₀ ∈ J) (he : ‖e‖ = 1)
    (hε : 0 < ε) (hp : ∀ m ∈ polar (K t₀), ε ≤ ⟪e,m⟫)
    (hr : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, u t x ∈ Ioo (0:ℝ) π)
    (hgraph : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e,
      ∃ m : E, (arc e x (u t x),m) ∈ M t ∧ ⟪arc e x (u t x),m⟫ = 0)
    (hg : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e,
      g t x = ⨆ w : {w // direction e x w}, (grad (u t) x w.val) ^ 2)
    (hd : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, ∀ w, direction e x w →
      DifferentiableAt ℝ (along (u t) x w) 0)
    (hQ : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, ∀ v, direction e x v →
      normalCurvature (u t) x (g t x) v ∈ Icc 0 H) :
    ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, ∀ v, direction e x v →
      ε ≤ sin (u t x) ∧ 1 ≤ slopeFactor (u t x) (g t x) ∧ slopeFactor (u t x) (g t x) ≤ ε⁻¹ ∧
      g t x ≤ (ε⁻¹)^2 ∧ |grad (u t) x v| ≤ ε⁻¹ ∧ |hess (u t) x v| ≤ hessianBound ε H := by
  intro t ht htt x hx v hv
  obtain ⟨m,hm,hz⟩ := hgraph t ht htt x hx
  have hn := (h.body t ht).supports _ hm
  have hmargin := hp m (polar_anti (h.nested _ ht _ ht₀ htt) hn)
  refine estimate hε he hx hv (hr t ht htt x hx) hn.1 ?_ hz hmargin
    (hg t ht htt x hx) (hd t ht htt x hx) (hQ t ht htt x hx v hv)
  intro z hz'
  obtain ⟨_,hP,_⟩ := hgraph t ht htt z hz'
  exact hn.2 _ ((h.body t ht).boundary _ hP)

end AncientSphere.Nested

