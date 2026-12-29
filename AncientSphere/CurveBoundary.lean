module

public import AncientSphere.CurveAzimuth

/-!
# Interior poles and coverage of the spherical boundary

For each supporting hemisphere, the average position is in its
interior unless the whole curve lies on the supporting equator. In
that case a fixed inward normal serves as the pole. Conversely every
boundary point of the intersection of the supporting hemispheres is a
point on the curve.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace

namespace AncientSphere.Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma unit_of_inner {v : E} (h : ⟪v,v⟫ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg v]

/-- Every regular closed convex curve admits a pole strictly inside all
its supporting hemispheres. -/
theorem curve_interior [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
    {X T N : ℝ → E} {v : ℝ → ℝ} (hper : Function.Periodic X 1)
    (hd : ∀ x, HasDerivAt X (v x • T x) x) (hv : ∀ x, 0 < v x)
    (hf : ∀ x, Frame3 (X x) (T x) (N x))
    (hs : ∀ x y, 0 ≤ ⟪X x,N y⟫) (hc : Continuous N) :
    ∃ q : E, ∀ x, 0 < ⟪N x,q⟫ := by
  by_cases he : ∃ y, ∀ x, ⟪X x,N y⟫ = 0
  · obtain ⟨y,hy⟩ := he
    refine ⟨N y,?_⟩
    intro x
    by_contra! h
    obtain ⟨z,hz⟩ := intermediate_value_univ x y
      (show Continuous (fun w => ⟪N w,N y⟫) by fun_prop)
      (show 0 ∈ Icc ⟪N x,N y⟫ ⟪N y,N y⟫ from ⟨h,by rw [(hf y).nn]; norm_num⟩)
    have hzero : HasDerivAt (fun w => ⟪X w,N y⟫) 0 z :=
      (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall hy)
    have hh := ((hd z).inner ℝ (hasDerivAt_const z (N y))).unique hzero
    rw [inner_zero_right,zero_add,real_inner_smul_left] at hh
    have hh' := (mul_eq_zero.mp hh).resolve_left (hv z).ne'
    have hbad := (hf z).squares dim (N y)
    change ⟪N z,N y⟫ = 0 at hz
    rw [hy,hh',hz,(hf y).nn] at hbad
    norm_num at hbad
  push Not at he
  have hX : Continuous X := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine ⟨∫ z in (0:ℝ)..1, X z,?_⟩
  intro y
  obtain ⟨x,hx⟩ := he y
  obtain ⟨u,hu,hu'⟩ := hper.exists_mem_Ico₀ zero_lt_one x
  have hp : 0 < ⟪N y,X u⟫ := by rw [← hu',real_inner_comm]; exact (hs x y).lt_of_ne hx.symm
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) (g := fun w => ⟪N y,X w⟫) zero_lt_one continuousOn_const (by fun_prop)
    (fun z _ => by rw [real_inner_comm]; exact hs z y) ⟨u,Ico_subset_Icc_self hu,hp⟩
  change 0 < innerSL ℝ (N y) (∫ z in (0:ℝ)..1, X z)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hX.intervalIntegrable _ _)]
  simpa only [intervalIntegral.integral_zero,innerSL_apply_apply] using h

namespace Slice

variable (S : Slice E)

private lemma position_unique {x y : ℝ} (h : S.Y x = S.Y y) : S.X x = S.X y := by
  rw [S.position x,S.position y,le_antisymm (S.meridian_order h) (S.meridian_order h.symm),h]

/-- The polar projection has points on every meridian. -/
private lemma polar_span (hper : Function.Periodic S.X 1) (z : E) :
    ∃ x ∈ J, ∃ a b : ℝ, 0 ≤ b ∧ z = a • S.e + b • S.Y x := by
  have hY : Function.Periodic S.Y 1 := by
    intro x
    simp only [Y,r,hper x]
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (f := fun y => ⟪S.Y y,z⟫) (S.diff_Y.continuous.inner continuous_const).continuousOn
  have hm : IsLocalMax (fun y => ⟪S.Y y,z⟫) x := by
    apply Eventually.of_forall
    intro y
    obtain ⟨u,hu,hu'⟩ := hY.exists_mem_Ico₀ zero_lt_one y
    change ⟪S.Y y,z⟫ ≤ _
    rw [hu']
    exact hmax (Ico_subset_Icc_self hu)
  have he := hm.hasDerivAt_eq_zero ((S.deriv_Y x).inner ℝ (hasDerivAt_const x z))
  rw [inner_zero_right,zero_add,real_inner_smul_left] at he
  have hz := (S.frame_polar x).expand S.dim z
  rw [(mul_eq_zero.mp he).resolve_left (S.angularSpeed_pos x).ne',zero_smul,add_zero] at hz
  refine ⟨x,hx,_,_,?_,hz⟩
  by_contra! hneg
  have hh (u : ℝ) (hu : u ∈ J) : S.Y u = S.Y x := by
    have hl : ⟪S.Y u,z⟫ ≤ ⟪S.Y x,z⟫ := hmax hu
    conv_lhs at hl => rw [hz,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      S.equatorial,mul_zero,zero_add]
    have hi : 1 ≤ ⟪S.Y u,S.Y x⟫ := by
      by_contra! hlt
      nlinarith
    have hh : ‖S.Y u - S.Y x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real,unit_of_inner (S.frame_polar x).tt,
        unit_of_inner (S.frame_polar u).tt]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (S.Y u - S.Y x)]))
  exact S.simple (1/2) (by constructor <;> norm_num)
    (S.position_unique ((hh _ (by constructor <;> norm_num)).trans
      (hh 0 (left_mem_Icc.mpr zero_le_one)).symm))

/-- The curve is exactly the spherical boundary of the intersection of
its supporting hemispheres. -/
theorem closed (hper : Function.Periodic S.X 1) :
    ClosedBoundary (fun x : J => S.X x) (fun x : J => S.N x) := by
  refine ⟨S.diffN.continuous.comp continuous_subtypeVal,
    fun x => unit_of_inner (S.frame x).xx,fun x => unit_of_inner (S.frame x).nn,
    fun x => (S.frame x).xn,?_⟩
  intro z hz hs hb
  obtain ⟨x,hx,a,b,hb',he⟩ := S.polar_span hper z
  let c := b / sin (S.r x)
  let d := a - c * cos (S.r x)
  have hc : 0 ≤ c := div_nonneg hb' (S.sin_r x).le
  have heq : z = c • S.X x + d • S.e := by
    have hh : c * sin (S.r x) = b := div_mul_cancel₀ _ (S.sin_r x).ne'
    rw [he,S.position x,smul_add,smul_smul,smul_smul,hh]
    unfold d
    module
  have h₁ : 0 ≤ d := by
    have hh : 0 ≤ ⟪z,S.N x⟫ := hs ⟨x,hx⟩
    rw [heq,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      (S.frame x).xn,mul_zero,zero_add,real_inner_comm] at hh
    exact nonneg_of_mul_nonneg_left hh (S.inward x)
  have h₂ : d ≤ 0 := by
    obtain ⟨y,hy⟩ := hb
    change ⟪z,S.N y⟫ = 0 at hy
    rw [heq,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm (S.N y) S.e] at hy
    by_contra! h
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hc (S.support x y))
      (mul_pos h (S.inward y))).ne' hy
  rw [le_antisymm h₂ h₁,zero_smul,add_zero] at heq
  rw [heq,norm_smul,unit_of_inner (S.frame x).xx,Real.norm_of_nonneg hc,mul_one] at hz
  rw [hz,one_smul] at heq
  exact ⟨⟨x,hx⟩,heq.symm⟩

end Slice
end AncientSphere.Curve
