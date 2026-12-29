module

public import AncientSphere.Estimates
public import AncientSphere.Directions

/-!
# Compactness estimates for the polar graph functions

A bounded Hessian controls the Taylor remainder along every great circle.
Comparing two expansions at a nearby third point bounds the modulus of
continuity of the first derivatives on the entire unit tangent bundle.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e x y v w : E} {u : E → ℝ} {a b B : ℝ}

/-- The Hessian is taken in round unit tangent directions. The vector G
represents the differential and need not be tangential. -/
structure C2Bound (e : E) (u : E → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  regular : ∀ x ∈ equator e, ∀ v, direction e x v →
    (∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ (along u x v) s) ∧
      DifferentiableAt ℝ (deriv (along u x v)) 0
  linear : ∀ x ∈ equator e, ∃ G : E, ‖G‖ ≤ B ∧
    ∀ v, direction e x v → grad u x v = ⟪v,G⟫
  bound : ∀ x ∈ equator e, ∀ v, direction e x v → |hess u x v| ≤ B

theorem meridian_dir (hx : x ∈ equator e) (hv : direction e x v) (s : ℝ) :
    direction e (arc x v s) (meridian x v s) := by
  have hn := meridian_norm_sq (r := s) (e := x) (x := v) hx.1
    ⟨hv.1.1,by rw [real_inner_comm,hv.2]⟩
  refine ⟨⟨by nlinarith [norm_nonneg (meridian x v s)],?_⟩,?_⟩
  · rw [meridian,inner_add_left,real_inner_smul_left,real_inner_smul_left,hx.2,hv.1.2]
    ring
  · have hvx : ⟪v,x⟫ = 0 := by rw [real_inner_comm,hv.2]
    simp only [arc,meridian,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,inner_self_one hx.1,inner_self_one hv.1.1,hv.2,hvx]
    ring

theorem arc_shift (x v : E) (s t : ℝ) :
    arc (arc x v s) (meridian x v s) t = arc x v (t + s) := by
  simp only [arc,meridian,sin_add,cos_add]
  module

theorem shifted_curve {f : ℝ → ℝ} {s : ℝ}
    (h : DifferentiableAt ℝ (fun t => f (t + s)) 0) :
    HasDerivAt f (deriv (fun t => f (t + s)) 0) s := by
  have ht := (hasDerivAt_id' s).sub_const s
  have he : HasDerivAt (fun t => f (t + s)) (deriv (fun t => f (t + s)) 0) (s - s) := by
    rw [sub_self]
    exact h.hasDerivAt
  simpa only [Function.comp_def,sub_add_cancel,mul_one] using he.comp (h := fun z => z - s) s ht

namespace C2Bound

theorem along_deriv (h : C2Bound e u B) (hx : x ∈ equator e) (hv : direction e x v) (s : ℝ) :
    HasDerivAt (along u x v) (grad u (arc x v s) (meridian x v s)) s := by
  have hh := (h.regular _ (arc_mem hx hv s) _ (meridian_dir hx hv s)).1.self_of_nhds
  have he : along u (arc x v s) (meridian x v s) = fun t => along u x v (t+s) := by
    ext t
    simp [along,arc_shift]
  rw [grad,he]
  rw [he] at hh
  exact shifted_curve hh

theorem along_second (h : C2Bound e u B) (hx : x ∈ equator e) (hv : direction e x v) (s : ℝ) :
    HasDerivAt (deriv (along u x v)) (hess u (arc x v s) (meridian x v s)) s := by
  have hh := (h.regular _ (arc_mem hx hv s) _ (meridian_dir hx hv s)).2
  have he : deriv (along u (arc x v s) (meridian x v s)) = fun t => deriv (along u x v) (t+s) := by
    ext t
    have hc : along u (arc x v s) (meridian x v s) = fun t => along u x v (t+s) := by
      ext t
      simp [along,arc_shift]
    rw [hc]
    simpa only [Function.comp_def,mul_one] using
      (((h.along_deriv hx hv (t+s)).differentiableAt.hasDerivAt).comp t
        ((hasDerivAt_id' t).add_const s)).deriv
  rw [hess,he]
  rw [he] at hh
  exact shifted_curve hh

theorem grad_bound (h : C2Bound e u B) (hx : x ∈ equator e) (hv : direction e x v) :
    |grad u x v| ≤ B := by
  obtain ⟨G,hG,hg⟩ := h.linear _ hx
  rw [hg _ hv]
  exact (abs_real_inner_le_norm _ _).trans (by rwa [hv.1.1,one_mul])

private theorem variation {f : ℝ → ℝ} (hd : ∀ t, DifferentiableAt ℝ f t)
    (hb : ∀ t, |deriv f t| ≤ B) (ha : 0 ≤ a) : |f a - f 0| ≤ B * a := by
  simpa only [Real.norm_eq_abs, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := a) (f := f) (C := B)
      (fun t _ => (hd t).hasDerivAt.hasDerivWithinAt)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hb t) a ⟨ha,le_rfl⟩

theorem step (h : C2Bound e u B) (hx : x ∈ equator e) (hv : direction e x v)
    (ha : 0 ≤ a) : |u (arc x v a) - u x| ≤ B * a := by
  have hd := h.along_deriv hx hv
  have hh := variation (f := along u x v) (fun t => (hd t).differentiableAt)
    (B := B) (fun t => by
      rw [(hd t).deriv]
      exact h.grad_bound (arc_mem hx hv t) (meridian_dir hx hv t)) ha
  simpa [along] using hh

theorem step_taylor (h : C2Bound e u B) (hx : x ∈ equator e) (hv : direction e x v)
    (ha : 0 ≤ a) : |u (arc x v a) - u x - a * grad u x v| ≤ B * a ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hd := h.along_deriv hx hv
  have hd' := h.along_second hx hv
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope (along u x v) ha
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
  have he' : deriv (along u x v) s * a = u (arc x v a) - u x := by
    rw [he,sub_zero,div_mul_cancel₀ _ ha.ne']
    simp [along]
  have hh := variation (f := deriv (along u x v)) (fun t => (hd' t).differentiableAt)
    (B := B) (fun t => by
      rw [(hd' t).deriv]
      exact h.bound _ (arc_mem hx hv t) _ (meridian_dir hx hv t)) hs.1.le
  rw [← he',mul_comm a,← sub_mul,abs_mul,abs_of_pos ha,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left hs.2.le h.pos.le)) ha.le

end C2Bound


theorem arc_between (hx : x ∈ equator e) (hy : y ∈ equator e)
    (hne : ∃ v, direction e x v) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 * ‖y-x‖ ∧
      ∃ v, direction e x v ∧ y = arc x v a := by
  let a := Real.arccos ⟪y,x⟫
  have ha : 0 ≤ a := arccos_nonneg _
  have haπ : a ≤ π := arccos_le_pi _
  have hxy := abs_real_inner_le_norm y x
  rw [hx.1,hy.1,mul_one,abs_le] at hxy
  have hc : cos a = ⟪y,x⟫ := cos_arccos hxy.1 hxy.2
  have hdist : ‖y-x‖ ^ 2 = 2 - 2 * cos a := by
    rw [norm_sub_sq_real,hx.1,hy.1,hc]
    ring
  have hab : a ≤ 2 * ‖y-x‖ := by
    have hh := Real.cos_le_one_sub_mul_cos_sq (show |a| ≤ π by rwa [abs_of_nonneg ha])
    rw [div_mul_eq_mul_div,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,
      div_le_iff₀ (by positivity)] at hh
    apply le_of_sq_le_sq _ (by positivity)
    have hπ : π^2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hπ (sub_nonneg.mpr (cos_le_one a))]
  refine ⟨a,ha,hab,?_⟩
  let z := y - cos a • x
  have hnorm : ‖z‖ ^ 2 = sin a ^ 2 := by
    unfold z
    rw [norm_sub_sq_real,norm_smul,hy.1,hx.1,mul_one,Real.norm_eq_abs,sq_abs,
      real_inner_smul_right,← hc]
    linarith [sin_sq_add_cos_sq a]
  have hsi := sin_nonneg_of_mem_Icc (show a ∈ Icc (0:ℝ) π from ⟨ha,haπ⟩)
  have heq : ‖z‖ = sin a := by nlinarith [norm_nonneg z]
  rcases hsi.eq_or_lt with hz | hz
  · have hzero := norm_eq_zero.mp (heq.trans hz.symm)
    obtain ⟨v,hv⟩ := hne
    refine ⟨v,hv,?_⟩
    rw [arc,← hz,zero_smul,add_zero]
    exact sub_eq_zero.mp hzero
  · refine ⟨(sin a)⁻¹ • z,⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),heq,inv_mul_cancel₀ hz.ne']
    · simp [z,real_inner_smul_left,inner_sub_left,hx.2,hy.2]
    · simp [z,real_inner_smul_right,inner_sub_right,hx.1,hc,real_inner_comm x y]
    · rw [arc,smul_inv_smul₀ hz.ne']
      exact (add_sub_cancel _ _).symm.trans (by unfold z; abel)

namespace C2Bound

variable [FiniteDimensional ℝ E] (hd : 3 ≤ Module.finrank ℝ E)
include hd

theorem lipschitz (h : C2Bound e u B) (hx : x ∈ equator e) (hy : y ∈ equator e) :
    |u y - u x| ≤ 2 * B * ‖y - x‖ := by
  obtain ⟨a,ha,ha',v,hv,rfl⟩ := arc_between hx hy (exists_direction hd e x)
  exact (h.step hx hv ha).trans (by linarith [mul_le_mul_of_nonneg_left ha' h.pos.le])

theorem chord (h : C2Bound e u B) (hx : x ∈ equator e) (hy : y ∈ equator e)
    {G : E} (hG : ‖G‖ ≤ B) (hg : ∀ v, direction e x v → grad u x v = ⟪v,G⟫) :
    |u y - u x - ⟪y-x,G⟫| ≤ 10 * B * ‖y - x‖ ^ 2 := by
  obtain ⟨a,ha,ha',v,hv,rfl⟩ := arc_between hx hy (exists_direction hd e x)
  have hπ : a ≤ 4 := by
    have hh := norm_sub_le (arc x v a) x
    rw [(arc_mem hx hv a).1,hx.1] at hh
    linarith
  have hs : |a - sin a| ≤ a ^ 2 := by
    have hh := Real.abs_sub_sin_le a
    rw [abs_of_nonneg ha] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg a)])
  have hc : |cos a - 1| ≤ a ^ 2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := a)]
  have heq : a * grad u x v - ⟪arc x v a - x,G⟫ =
      (a - sin a) * grad u x v - (cos a - 1) * ⟪x,G⟫ := by
    rw [hg _ hv,arc,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    ring
  have h₁ := mul_le_mul hs (h.grad_bound hx hv) (abs_nonneg _) (sq_nonneg a)
  have h₂ := mul_le_mul hc ((abs_real_inner_le_norm x G).trans (by rwa [hx.1,one_mul] : _ ≤ B))
    (abs_nonneg _) (by positivity)
  have h₃ := abs_sub ((a - sin a) * grad u x v) ((cos a - 1) * ⟪x,G⟫)
  rw [← heq,abs_mul,abs_mul] at h₃
  have h₄ := abs_sub_le (u (arc x v a) - u x) (a * grad u x v) ⟪arc x v a - x,G⟫
  have hsq := pow_le_pow_left₀ ha ha' 2
  linarith [h.step_taylor hx hv ha,mul_le_mul_of_nonneg_left hsq h.pos.le]


private theorem variation_linear (h : C2Bound e u B)
    (hx : x ∈ equator e) (hy : y ∈ equator e) (hw : direction e y w)
    {G G' : E} (hG : ‖G‖ ≤ B) (hG' : ‖G'‖ ≤ B)
    (hg : ∀ v, direction e x v → grad u x v = ⟪v,G⟫)
    (hg' : ∀ v, direction e y v → grad u y v = ⟪v,G'⟫) :
    |⟪w,G-G'⟫| ≤ 63 * B * ‖y-x‖ := by
  by_cases hxy : y = x
  · subst y
    rw [inner_sub_right,← hg _ hw,← hg' _ hw]
    simp
  let d := ‖y-x‖
  let z := arc y w d
  let W := G-G'
  have hB := h.pos
  have hd0 : 0 < d := norm_sub_pos_iff.mpr hxy
  have hd2 : d ≤ 2 := by
    have := norm_sub_le y x
    rw [hy.1,hx.1] at this
    exact this.trans (by norm_num)
  have hz : z ∈ equator e := arc_mem hy hw d
  have hzy : ‖z-y‖ ≤ d := by
    apply le_of_sq_le_sq _ hd0.le
    rw [norm_sub_sq_real,hz.1,hy.1]
    have hzy' : ⟪z,y⟫ = cos d := by
      have hw' : ⟪w,y⟫ = 0 := by rw [real_inner_comm,hw.2]
      simp [z,arc,inner_add_left,real_inner_smul_left,hy.1,hw']
    rw [hzy']
    linarith [Real.one_sub_sq_div_two_le_cos (x := d)]
  have hzx : ‖z-x‖ ≤ 2*d := by linarith [norm_sub_le_norm_sub_add_norm_sub z y x]
  have h₁ : |u z - u x - ⟪z-x,G⟫| ≤ 40 * B * d^2 := by
    apply (h.chord hd hx hz hG hg).trans
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzx 2) hB.le]
  have h₂ : |u z - u y - ⟪z-y,G'⟫| ≤ 10 * B * d^2 :=
    (h.chord hd hy hz hG' hg').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzy 2) (by positivity))
  have h₃ : |u y - u x - ⟪y-x,G⟫| ≤ 10 * B * d^2 := h.chord hd hx hy hG hg
  have hdiff : |⟪z-y,W⟫| ≤ 60 * B * d^2 := by
    simp only [W,inner_sub_left,inner_sub_right,abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith
  have hW : ‖W‖ ≤ 2 * B := by unfold W; linarith [norm_sub_le G G']
  have hs : |d - sin d| ≤ d ^ 2 := by
    have hh := Real.abs_sub_sin_le d
    rw [abs_of_pos hd0] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hd2 (sq_nonneg d)])
  have hc : |cos d - 1| ≤ d ^ 2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := d)]
  have h₄ := mul_le_mul hs ((abs_real_inner_le_norm w W).trans
    (by rwa [hw.1.1,one_mul] : _ ≤ 2 * B)) (abs_nonneg _) (sq_nonneg d)
  have h₅ := mul_le_mul hc ((abs_real_inner_le_norm y W).trans
    (by rwa [hy.1,one_mul] : _ ≤ 2 * B)) (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at h₄ h₅
  rw [abs_le,show z = arc y w d from rfl,arc,inner_sub_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left] at hdiff
  change |⟪w,W⟫| ≤ 63 * B * d
  apply le_of_mul_le_mul_left _ hd0
  rw [← abs_of_pos hd0,← abs_mul,abs_of_pos hd0,abs_le]
  constructor <;> linarith

theorem grad_lipschitz (h : C2Bound e u B)
    (hx : x ∈ equator e) (hv : direction e x v)
    (hy : y ∈ equator e) (hw : direction e y w) :
    |grad u x v - grad u y w| ≤ 63 * B * (‖x-y‖ + ‖v-w‖) := by
  obtain ⟨G,hG,hg⟩ := h.linear _ hx
  obtain ⟨G',hG',hg'⟩ := h.linear _ hy
  have h1 := h.variation_linear hd hx hy hw hG hG' hg hg'
  rw [inner_sub_right,norm_sub_rev y x] at h1
  have h2 := (abs_real_inner_le_norm (v-w) G).trans
    (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
  rw [inner_sub_left] at h2
  rw [hg _ hv,hg' _ hw]
  apply (abs_sub_le _ ⟪w,G⟫ _).trans
  linarith [mul_nonneg h.pos.le (norm_nonneg (v-w))]

end C2Bound
end AncientSphere.Graph

