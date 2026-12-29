module

public import Mathlib

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph
open Real

/-- Slope factor in (2.4), with g the squared length of the gradient. -/
def slopeFactor (r g : ℝ) := √(sin r ^ 2 + g) / sin r

/-- The denominator of the normal curvature in a unit direction. -/
def denom (r g p : ℝ) := slopeFactor r g * (sin r ^ 2 + p ^ 2)

/-- The Rayleigh quotient of (2.4) in a round unit direction. Here p is the
first derivative and b is the second derivative on the corresponding great circle. -/
def quotient (r g p b : ℝ) :=
  (cot r * (sin r ^ 2 + 2*p^2) - b) / denom r g p

lemma sin_lower {w : ℝ} (hw : π/4 ≤ w) (h : w ≤ π/2) : 1/2 ≤ sin w := by
  have hh := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ π/4) h hw
  rw [sin_pi_div_four] at hh
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

lemma factor_one {w g : ℝ} (hs : 0 < sin w) (hg : 0 ≤ g) : 1 ≤ slopeFactor w g := by
  rw [slopeFactor,le_div_iff₀ hs,one_mul]
  exact le_sqrt_of_sq_le (by linarith)

lemma denom_pos {r g : ℝ} (p : ℝ) (hr : 0 < sin r) (hg : 0 ≤ g) :
    0 < denom r g p := by
  exact mul_pos (lt_of_lt_of_le zero_lt_one (factor_one hr hg)) (by positivity)

lemma factor_anti {w u g : ℝ} (hw : 0 < sin w) (h : sin w ≤ sin u) (hg : 0 ≤ g) :
    slopeFactor u g ≤ slopeFactor w g := by
  have hu := hw.trans_le h
  rw [slopeFactor,slopeFactor,div_le_div_iff₀ hu hw]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le h 2) hg]

lemma factor_change {w u g B : ℝ} (hb : 0 < B) (hw : 1 ≤ B * sin w) (h : sin w ≤ sin u)
    (hwu : w ≤ u) (hg : 0 ≤ g) :
    slopeFactor w g ≤ slopeFactor u g * (1 + B*(u-w)) := by
  have hw' : 0 < sin w := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hb.le
  have hu := hw'.trans_le h
  have hs : sin u - sin w ≤ u-w :=
    (le_abs_self _).trans ((abs_sin_sub_sin_le u w).trans_eq (abs_of_nonneg (by linarith)))
  have ht : sin u ≤ (1 + B*(u-w)) * sin w := by nlinarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hwu)]
  calc
    _ ≤ √(sin u ^ 2 + g) / sin w :=
      div_le_div_of_nonneg_right (sqrt_le_sqrt (by nlinarith)) hw'.le
    _ = slopeFactor u g * (sin u / sin w) := by
      unfold slopeFactor
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hw').mpr ht)
      (zero_le_one.trans (factor_one hu hg))

lemma cot_change {w u B : ℝ} (hb : 0 < B) (hw : 1 ≤ B * sin w) (h : sin w ≤ sin u) (hwu : w ≤ u) :
    cot w - cot u ≤ B^2 * (u-w) := by
  have hw' : 0 < sin w := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hb.le
  have hu := hw'.trans_le h
  have he : cot w - cot u = sin (u-w) / (sin w * sin u) := by
    rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,sin_sub]
    field_simp
  rw [he, div_le_iff₀ (mul_pos hw' hu)]
  have hs : 1 ≤ B^2 * (sin w * sin u) := by
    have hl := hw.trans (mul_le_mul_of_nonneg_left h hb.le)
    nlinarith only [one_le_mul_of_one_le_of_one_le hw hl]
  nlinarith only [sin_le (sub_nonneg.mpr hwu),mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hwu)]

lemma denom_change {w u g B : ℝ} (p : ℝ) (hb : 0 < B) (hw : 1 ≤ B * sin w) (h : sin w ≤ sin u)
    (hwu : w ≤ u) (hg : 0 ≤ g) :
    denom u g p ≤ (1 + 2*B^2*(u-w)) * denom w g p := by
  have hw' : 0 < sin w := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hb.le
  have hs : sin u - sin w ≤ u-w :=
    (le_abs_self _).trans ((abs_sin_sub_sin_le u w).trans_eq (abs_of_nonneg (by linarith)))
  have h1 : sin u ^ 2 - sin w ^ 2 ≤ 2*(u-w) := by
    nlinarith [sin_le_one u,sin_le_one w]
  have h2 : 1 ≤ B^2 * (sin w ^ 2 + p ^ 2) := by
    nlinarith only [one_le_pow₀ hw (n := 2),sq_nonneg (B * p)]
  unfold denom
  calc
    _ ≤ slopeFactor w g * (sin u ^ 2 + p ^ 2) :=
      mul_le_mul_of_nonneg_right (factor_anti hw' h hg) (by positivity)
    _ ≤ slopeFactor w g * ((1+2*B^2*(u-w)) * (sin w ^ 2 + p ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (factor_one hw' hg))
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hwu)]
    _ = _ := by ring

end Graph
end AncientSphere
