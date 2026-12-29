module

public import Mathlib

/-!
# The axis of a geodesic sphere

A linear function is constant on a geodesic sphere only if its
representing vector is parallel to the pole.
-/

@[expose] public section

noncomputable section

open Set Real
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem latitude_axis {e w : E} {c d : ℝ} (he : ‖e‖ = 1) (hc : c ∈ Ico (0:ℝ) 1)
    (h : ∀ z : E, ‖z‖ = 1 → ⟪z,e⟫ = c → ⟪z,w⟫ = d) : w = ⟪w,e⟫ • e := by
  by_contra hn
  let v := w - ⟪w,e⟫ • e
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hve : ⟪v,e⟫ = 0 := by
    simp [v,inner_sub_left,real_inner_smul_left,he]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hv.ne']
  have hue : ⟪u,e⟫ = 0 := by simp [u,real_inner_smul_left,hve]
  have heu : ⟪e,u⟫ = 0 := (real_inner_comm _ _).trans hue
  have hs : 0 < 1 - c^2 := by nlinarith [hc.1,hc.2]
  let a := √(1-c^2)
  have ha : 0 < a := sqrt_pos.mpr hs
  have hsquare : a^2 = 1 - c^2 := sq_sqrt hs.le
  have compare (b : ℝ) (hb : b^2 = 1 - c^2) : c * ⟪e,w⟫ + b * ⟪u,w⟫ = d := by
    rw [← real_inner_smul_left,← real_inner_smul_left,← inner_add_left]
    apply h
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [norm_add_sq_real,norm_smul,norm_smul,he,hu,real_inner_smul_left,
        real_inner_smul_right,heu,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
        sq_abs,sq_abs,hb]
      ring
    · simp [inner_add_left,real_inner_smul_left,he,hue]
  have hzero : ⟪u,w⟫ = 0 := by
    apply (mul_eq_zero.mp (show a * ⟪u,w⟫ = 0 by
      linarith [compare a hsquare, compare (-a) (by rwa [neg_sq])])).resolve_left ha.ne'
  have horth : ⟪u,v⟫ = 0 := by rw [show v = _ from rfl,inner_sub_right,
    real_inner_smul_right,hue,hzero,mul_zero,sub_zero]
  rw [show u = _ from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq] at horth
  exact (mul_pos (inv_pos.mpr hv) (sq_pos_of_pos hv)).ne' horth

end AncientSphere
