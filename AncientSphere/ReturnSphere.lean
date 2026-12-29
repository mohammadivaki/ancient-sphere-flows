module

public import AncientSphere.Projection
public import AncientSphere.Blaschke

/-!
# Pulling the Euclidean rolling ball back to the sphere

The projected cap lies in the tangent Euclidean ball. Every point of the latter
in the stereographic plane lies on a segment from the origin to the projected
hypersurface. Along each such segment the spherical support inequalities hold.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere.Stereo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {M : Set (E × E)} {H ε A B : ℝ} {y : E}

private theorem cap_inside_projected_ball {x z n : E} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hy : ‖y‖ = 1) (hn : ‖n‖ = 1) (hxn : ⟪x,n⟫ = 0)
    (he : 0 < ε) (hi : ε ≤ ⟪y,n⟫)
    (ha : 0 < A) (hb : 0 < B) (hB : A ≤ B * (ε^2/2))
    (hcap : B ≤ ⟪z,B • x + n⟫) :
    0 < d y z ∧ ‖proj y z - (proj y x + A⁻¹ • normal y x n)‖ ≤ A⁻¹ := by
  rw [inner_add_right, real_inner_smul_right] at hcap
  have hgap := sub_nonneg.mpr (le_one_inner hz hx)
  have hc : B * (1 - ⟪z,x⟫) ≤ ⟪z,n⟫ := by linarith
  have hzn := (mul_nonneg hb.le hgap).trans hc
  have hdx := lower hx hy hn hxn.ge he hi
  have hdz := lower hz hy hn hzn he hi
  have hε : 0 < ε ^ 2 / 2 := by positivity
  have h₁ := hε.trans_le hdx
  have h₂ := hε.trans_le hdz
  have hA := hB.trans (mul_le_mul_of_nonneg_left hdx hb.le)
  have bound : A * ‖proj y z - proj y x‖ ^ 2 ≤ 2 * (⟪z,n⟫ / d y z) := by
    rw [gap_sq hx hz hy h₁ h₂]
    field_simp
    linarith [mul_le_mul_of_nonneg_right hA hgap, mul_le_mul_of_nonneg_right hc h₁.le]
  have hdist := distance_plane hx hz hy hxn h₁ h₂
  have hnn := mul_nonneg (he.le.trans hi) (sq_nonneg ‖proj y z - proj y x‖)
  have hball : A * ‖proj y z - proj y x‖ ^ 2 ≤
      2 * ⟪proj y z - proj y x,normal y x n⟫ := by linarith
  refine ⟨h₂, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [← sub_sub, norm_sub_sq_real, norm_smul, norm_normal hx hy hn hxn h₁,
    mul_one, Real.norm_of_nonneg (by positivity), real_inner_smul_right]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hball ha.le]


private theorem radial_segment
    (h : NormalLift M H) (hy : ‖y‖ = 1) (he : 0 < ε)
    (hi : ∀ p ∈ M, ε ≤ ⟪y,p.2⟫)
    (hrad : ∀ v : E, ‖v‖ = 1 → ⟪v,y⟫ = 0 →
      ∃ p ∈ M, ∃ s : ℝ, 0 < s ∧ proj y p.1 = s • v)
    {w : E} (hw : ⟪w,y⟫ = 0)
    (hplane : ∀ q ∈ lift y '' M, 0 ≤ ⟪w-q.1,q.2⟫) :
    ∃ p ∈ M, ∃ a : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ w = a • proj y p.1 := by
  by_cases hw0 : w = 0
  · obtain ⟨p,hp⟩ := h.nonempty
    exact ⟨p,hp,0,⟨le_rfl,zero_le_one⟩,by simp [hw0]⟩
  have hw' := norm_pos_iff.mpr hw0
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, hw'.ne']
  have hvy : ⟪v,y⟫ = 0 := by simp [v, real_inner_smul_left, hw]
  obtain ⟨p,hp,s,hs,hp'⟩ := hrad v hv hvy
  let a := ‖w‖ / s
  have heq : w = a • proj y p.1 := by
    rw [hp', smul_smul, show a * s = ‖w‖ from div_mul_cancel₀ _ hs.ne']
    exact (smul_inv_smul₀ hw'.ne' w).symm
  have hd : 0 < d y p.1 := lt_of_lt_of_le (by positivity)
    (lower (h.point p hp) hy (h.normal p hp) (h.orth p hp).ge he (hi p hp))
  have hin := inradius (h.point p hp) hy (h.orth p hp) hd
  have hpos : 0 < -⟪proj y p.1,normal y p.1 p.2⟫ := by
    rw [hin]
    exact div_pos (he.trans_le (hi p hp)) hd
  have htest := hplane _ (mem_image_of_mem (lift y) hp)
  change 0 ≤ ⟪w - proj y p.1,normal y p.1 p.2⟫ at htest
  rw [heq, inner_sub_left, real_inner_smul_left] at htest
  refine ⟨p,hp,a,⟨div_nonneg hw'.le hs.le,?_⟩,heq⟩
  exact le_of_mul_le_mul_right (by linarith) hpos


private theorem score_segment {x z n : E} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hy : ‖y‖ = 1) (h₁ : 0 < d y x) (h₂ : 0 < d y z)
    (hxn : 0 ≤ ⟪x,n⟫) (hyn : 0 ≤ ⟪y,n⟫)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (heq : proj y z = a • proj y x) :
    0 ≤ ⟪z,n⟫ := by
  have hs : 0 ≤ ⟪proj y x,n⟫ + (1 - ‖proj y x‖^2) * ⟪y,n⟫ / 2 := by
    rw [score hx hy h₁]
    exact div_nonneg hxn h₁.le
  have hc : 0 ≤ (1-a) * (1 + a * ‖proj y x‖^2) * ⟪y,n⟫ := by
    have := ha.1
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (by positivity)) hyn
  suffices hh : 0 ≤ ⟪z,n⟫ / d y z by simpa using (le_div_iff₀ h₂).mp hh
  rw [← score hz hy h₂, heq, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linarith [mul_nonneg ha.1 hs]


/-- The tangent Euclidean ball pulls back to a spherical cap of cotangent
radius B contained in the original body. -/
theorem pullback_ball (bd : Body K M) (h : NormalLift M H)
    (hy : ‖y‖ = 1) (he : 0 < ε) (hi : ∀ p ∈ M, ε ≤ ⟪y,p.2⟫)
    (hrad : ∀ v : E, ‖v‖ = 1 → ⟪v,y⟫ = 0 →
      ∃ p ∈ M, ∃ s : ℝ, 0 < s ∧ proj y p.1 = s • v)
    (ha : 0 < A) (hb : 0 < B) (hB : A ≤ B * (ε^2/2))
    (p : E × E) (hp : p ∈ M)
    (hball : ∀ z : E, ‖z - ((lift y p).1 + A⁻¹ • (lift y p).2)‖ ≤ A⁻¹ →
      ∀ q ∈ lift y '' M, 0 ≤ ⟪z-q.1,q.2⟫) :
    ∀ z : E, ‖z‖ = 1 → B ≤ ⟪z,B • p.1 + p.2⟫ → z ∈ K := by
  intro z hz hcap
  obtain ⟨hdz,hb'⟩ := cap_inside_projected_ball (h.point p hp) hz hy (h.normal p hp)
    (h.orth p hp) he (hi p hp) ha hb hB hcap
  obtain ⟨q,hq,a,ha',heq⟩ := radial_segment h hy he hi hrad (orth hy hdz) (hball _ hb')
  have hdq : 0 < d y q.1 := lt_of_lt_of_le (by positivity)
    (lower (h.point q hq) hy (h.normal q hq) (h.orth q hq).ge he (hi q hq))
  apply bd.closedHull
  intro m hm
  exact score_segment (h.point q hq) hz hy hdq hdz
    ((bd.supports m hm).2 _ (bd.boundary q hq)) (he.le.trans (hi m hm)) ha' heq

/-- A radial graph over the equator projects onto a Euclidean radial graph. -/
theorem radial_of_graph (hy : ‖y‖ = 1)
    (hgraph : ∀ v : E, ‖v‖ = 1 → ⟪v,y⟫ = 0 →
      ∃ (r : ℝ) (n : E), r ∈ Ioo (0 : ℝ) Real.pi ∧
        (Real.cos r • y + Real.sin r • v,n) ∈ M) :
    ∀ v : E, ‖v‖ = 1 → ⟪v,y⟫ = 0 →
      ∃ p ∈ M, ∃ s : ℝ, 0 < s ∧ proj y p.1 = s • v := by
  intro v hv hvy
  obtain ⟨r,n,hr,hm⟩ := hgraph v hv hvy
  have hs := Real.sin_pos_of_mem_Ioo hr
  have hc : 0 < 1 + Real.cos r := by
    nlinarith [Real.sin_sq_add_cos_sq r, sq_pos_of_pos hs]
  refine ⟨_,hm,(1 + Real.cos r)⁻¹ * Real.sin r, by positivity, ?_⟩
  have he : d y (Real.cos r • y + Real.sin r • v) = 1 + Real.cos r := by
    simp [d,inner_add_left,real_inner_smul_left,hy,hvy]
  change proj y (Real.cos r • y + Real.sin r • v) = _
  rw [proj, he, add_right_comm, show Real.cos r • y + y = (1 + Real.cos r) • y by module,
    smul_add, inv_smul_smul₀ hc.ne', smul_smul]
  abel

end AncientSphere.Stereo

