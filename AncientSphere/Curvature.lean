module

public import AncientSphere.Motion

/-!
# The second fundamental form of a polar graph

Equation (2.4) along a great circle in the equator. We compute both variations
of the graph in the ambient Euclidean space and take the normal component of
the acceleration.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e x v m : E} {u : E → ℝ} {g : ℝ}

/-- The lift of a great circle of the equator to the graph of u. -/
def polarCurve (e : E) (u : E → ℝ) (x v : E) (s : ℝ) : E :=
  arc e (arc x v s) (along u x v s)

@[simp] theorem polarCurve_zero (e : E) (u : E → ℝ) (x v : E) :
    polarCurve e u x v 0 = arc e x (u x) := by simp [polarCurve, along]

private theorem meridian_variation (x v : E) (s : ℝ) :
    HasDerivAt (meridian x v) (-arc x v s) s := by
  apply (((hasDerivAt_sin s).neg.smul_const x).add
    ((hasDerivAt_cos s).smul_const v)).congr_deriv
  unfold arc
  module

private theorem curve_deriv (e : E) {s : ℝ} (hd : DifferentiableAt ℝ (along u x v) s) :
    HasDerivAt (polarCurve e u x v)
      (deriv (along u x v) s • meridian e (arc x v s) (along u x v s) +
        sin (along u x v s) • meridian x v s) s := by
  apply ((hd.hasDerivAt.cos.smul_const e).add
    (hd.hasDerivAt.sin.smul (arc_deriv x v s))).congr_deriv
  unfold meridian
  module

private theorem graph_meridian_deriv (e : E) {s : ℝ} (hd : DifferentiableAt ℝ (along u x v) s) :
    HasDerivAt (fun z => meridian e (arc x v z) (along u x v z))
      (-deriv (along u x v) s • polarCurve e u x v s +
        cos (along u x v s) • meridian x v s) s := by
  apply ((hd.hasDerivAt.sin.neg.smul_const e).add
    (hd.hasDerivAt.cos.smul (arc_deriv x v s))).congr_deriv
  unfold polarCurve arc
  module


theorem polarCurve_velocity (e : E) (hd : DifferentiableAt ℝ (along u x v) 0) :
    deriv (polarCurve e u x v) 0 =
      grad u x v • meridian e x (u x) + sin (u x) • v := by
  simpa only [grad, show along u x v 0 = u x by simp [along], arc_zero, meridian_zero] using
    (curve_deriv e hd).deriv

theorem polarCurve_acceleration (e : E)
    (hd : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ (along u x v) z)
    (h₂ : DifferentiableAt ℝ (deriv (along u x v)) 0) :
    HasDerivAt (deriv (polarCurve e u x v))
      (hess u x v • meridian e x (u x) - (grad u x v) ^ 2 • arc e x (u x) +
        (2 * grad u x v * cos (u x)) • v - sin (u x) • x) 0 := by
  have h₁ := hd.self_of_nhds
  have h := (h₂.hasDerivAt.smul (graph_meridian_deriv e h₁)).add
    (h₁.hasDerivAt.sin.smul (meridian_variation x v 0))
  apply (h.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [hd] with z hz
    exact (curve_deriv e hz).deriv
  simp only [grad, hess, show along u x v 0 = u x by simp [along], polarCurve_zero,
    arc_zero, meridian_zero]
  module


theorem polarCurve_metric (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hv : direction e x v) (hd : DifferentiableAt ℝ (along u x v) 0) :
    ‖deriv (polarCurve e u x v) 0‖ ^ 2 = sin (u x) ^ 2 + grad u x v ^ 2 := by
  have hm : ⟪meridian e x (u x),v⟫ = 0 := by
    rw [meridian, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm v e, hv.1.2, hv.2]
    ring
  rw [polarCurve_velocity e hd, norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_right, hm, norm_smul, norm_smul, hv.1.1, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, meridian_norm_sq he hx]
  ring


/-- The polar metric and second fundamental form in (2.4), normalized by the
length squared of the lifted tangent. -/
theorem polarCurve_curvature (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hv : direction e x v) (hr : u x ∈ Ioo (0 : ℝ) π) (hg : 0 ≤ g)
    (hz : ⟪arc e x (u x),m⟫ = 0)
    (hc : ⟪meridian e x (u x),m⟫ = -1 / slopeFactor (u x) g)
    (ht : grad u x v * ⟪meridian e x (u x),m⟫ + sin (u x) * ⟪v,m⟫ = 0)
    (hd : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ (along u x v) z)
    (h₂ : DifferentiableAt ℝ (deriv (along u x v)) 0) :
    ⟪deriv (deriv (polarCurve e u x v)) 0,m⟫ / ‖deriv (polarCurve e u x v) 0‖ ^ 2 =
      normalCurvature u x g v := by
  have hs := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hp : 0 < slopeFactor (u x) g := by unfold slopeFactor; positivity
  have hvm : ⟪v,m⟫ = grad u x v / (slopeFactor (u x) g * sin (u x)) := by
    rw [hc] at ht
    field_simp at ht ⊢
    linarith
  rw [(polarCurve_acceleration e hd h₂).deriv, polarCurve_metric he hx hv hd.self_of_nhds,
    inner_sub_left, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, hz, (pole_components hz).2, hc, hvm,
    normalCurvature, quotient, denom, cot_eq_cos_div_sin]
  field_simp
  ring


theorem polarCurve_regular (e : E)
    (hd : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ (along u x v) z)
    (h₂ : DifferentiableAt ℝ (deriv (along u x v)) 0) :
    (∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ (polarCurve e u x v) z) ∧
    DifferentiableAt ℝ (deriv (polarCurve e u x v)) 0 :=
  ⟨hd.mono (fun _ hz => (curve_deriv e hz).differentiableAt),
    (polarCurve_acceleration e hd h₂).differentiableAt⟩

/-- Equation (2.4) at a point of support of the polar graph. -/
theorem polar_second_form (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hv : direction e x v) (hr : u x ∈ Ioo (0 : ℝ) π) (hg : 0 ≤ g)
    (hm : ‖m‖ = 1)
    (hs : ∀ z ∈ equator e, 0 ≤ ⟪arc e z (u z),m⟫)
    (hz : ⟪arc e x (u x),m⟫ = 0)
    (hp : 0 < ⟪e,m⟫)
    (hgrad : g = ⨆ w : {w // direction e x w}, (grad u x w.val) ^ 2)
    (hd : ∀ w, direction e x w → (∀ᶠ z in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (along u x w) z) ∧ DifferentiableAt ℝ (deriv (along u x w)) 0) :
    ⟪deriv (deriv (polarCurve e u x v)) 0,m⟫ / ‖deriv (polarCurve e u x v) 0‖ ^ 2 =
      normalCurvature u x g v := by
  have hc := normal_component he hx hr hm hs hz hp ⟨v,hv⟩ hgrad
    (fun w hw => (hd w hw).1.self_of_nhds)
  have ht := spatial_contact hx hs hz hv (hd v hv).1.self_of_nhds
  exact polarCurve_curvature he hx hv hr hg hz hc ht (hd v hv).1 (hd v hv).2

end AncientSphere.Graph

