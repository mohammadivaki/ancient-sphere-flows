module

public import AncientSphere.Tilt

/-!
# Proposition 6.4

The height difference is estimated by the spherical distance of the equatorial
projections. On the band of heights in [0, π/4] we may take the projection
constant to be 4, even if the second point lies outside this band.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e V z z' : E} {d α r : ℝ} {f : E → ℝ}

/-- The chord bound used in the proof of Proposition 6.4. -/
theorem arcsin_chord {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    arcsin s ≤ π / 2 * s := by
  apply (arcsin_le_iff_le_sin ⟨by linarith,hs'⟩
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩).mpr
  exact le_sin_mul hs hs'

private theorem equatorial_component (he : ‖e‖ = 1) (x : E) :
    ‖x - ⟪x,e⟫ • e‖ ≤ ‖x‖ := by
  have hh : ‖x - ⟪x,e⟫ • e‖ ^ 2 = ‖x‖ ^ 2 - ⟪x,e⟫ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  nlinarith [norm_nonneg x, sq_nonneg ⟪x,e⟫]

private theorem arc_height (he : ‖e‖ = 1) (hz : z ∈ equator e) (s : ℝ) :
    ⟪Graph.arc e z s,e⟫ = cos s := by
  rw [Graph.arc, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_one he,
    hz.2]
  ring

private theorem cos_height {a : ℝ} (ha : a ∈ Icc 0 (π/4)) : 1 / 2 ≤ cos a := by
  have h := cos_le_cos_of_nonneg_of_le_pi ha.1 (by linarith [pi_pos]) ha.2
  rw [cos_pi_div_four] at h
  linarith [show (1 : ℝ) ≤ √2 by exact le_sqrt_of_sq_le (by norm_num)]


/-- Lipschitz estimate for the projection on the equator. The projections of
the two points written in polar coordinates are z and z'. -/
theorem projection_estimate (he : ‖e‖ = 1) (hz : z ∈ equator e) (hz' : z' ∈ equator e)
    {a : ℝ} (ha : a ∈ Icc 0 (π/4)) (hr : r ∈ Ioo 0 π) :
    ‖z - z'‖ ≤ 4 * ‖Graph.arc e z (π/2 - a) - Graph.arc e z' r‖ := by
  let X := Graph.arc e z (π/2 - a)
  let Y := Graph.arc e z' r
  have hh : X - Y - ⟪X - Y,e⟫ • e = cos a • z - sin r • z' := by
    unfold X Y
    rw [inner_sub_left, arc_height he hz, arc_height he hz', Graph.arc, Graph.arc,
      sin_pi_div_two_sub]
    module
  have hproj := equatorial_component he (X - Y)
  rw [hh] at hproj
  have hc : 0 ≤ cos a := by linarith [cos_height ha]
  have hs := (sin_pos_of_mem_Ioo hr).le
  have hn := abs_norm_sub_norm_le (cos a • z) (sin r • z')
  rw [norm_smul, norm_smul, hz.1, hz'.1, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg hs, mul_one, mul_one] at hn
  have htri := norm_sub_le_norm_sub_add_norm_sub (cos a • z) (sin r • z') (cos a • z')
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc,
    Real.norm_eq_abs, hz'.1, mul_one, abs_sub_comm (sin r)] at htri
  change _ ≤ 4 * ‖X - Y‖
  linarith [mul_le_mul_of_nonneg_right (cos_height ha) (norm_nonneg (z - z'))]


private theorem sine_height_bound (ha : 0 ≤ α)
    (hlip : ∀ x ∈ equator e, ∀ y ∈ equator e, |f x - f y| ≤ α * (2 * arcsin (‖x-y‖/2)))
    (hz : z ∈ equator e) (hz' : z' ∈ equator e) :
    sin (f z') - sin (f z) ≤ π / 2 * ‖z-z'‖ * α := by
  have hh : ‖z-z'‖ / 2 ≤ 1 := by linarith [norm_sub_le z z', hz.1, hz'.1]
  calc
    _ ≤ |sin (f z) - sin (f z')| := by rw [abs_sub_comm]; apply le_abs_self
    _ ≤ |f z - f z'| := abs_sin_sub_sin_le _ _
    _ ≤ α * (2 * arcsin (‖z-z'‖/2)) := hlip z hz z' hz'
    _ ≤ α * (2 * (π / 2 * (‖z-z'‖/2))) := by
      gcongr; exact arcsin_chord (by positivity) hh
    _ = _ := by ring

/-- Proposition 6.4 with l = 4 and α at most 2d/(π l). Here d is a lower
bound for sin δ and the projected reflected point has direction z'. -/
theorem proposition_6_4
    (he : ‖e‖ = 1) (hv : ‖V‖ = 1) (_hd : 0 < d) (htilt : d ≤ -⟪e,V⟫)
    (ha : 0 ≤ α) (ha' : α ≤ d / (2 * π))
    (hb : ∀ x ∈ equator e, f x ∈ Icc 0 (π/4))
    (hlip : ∀ x ∈ equator e, ∀ y ∈ equator e, |f x - f y| ≤ α * (2 * arcsin (‖x-y‖/2)))
    (hz : z ∈ equator e) (hz' : z' ∈ equator e) (hr : r ∈ Ioo 0 π)
    (hp : 0 < ⟪Graph.arc e z (π/2 - f z),V⟫)
    (hmirror : mirror V (Graph.arc e z (π/2 - f z)) = Graph.arc e z' r) :
    r ≤ π/2 - f z' := by
  let X := Graph.arc e z (π/2 - f z)
  have heX : ⟪X,e⟫ = sin (f z) := by
    unfold X
    rw [arc_height he hz, cos_pi_div_two_sub]
  have hproj := projection_estimate he hz hz' (hb z hz) hr
  rw [← hmirror, norm_sub_rev (Graph.arc e z (π/2 - f z))] at hproj

  have hs : sin (f z') - sin (f z) ≤ d * ‖mirror V X - X‖ := by
    calc
      _ ≤ π / 2 * ‖z-z'‖ * α := sine_height_bound ha hlip hz hz'
      _ ≤ π / 2 * (4 * ‖mirror V X - X‖) * α := by gcongr
      _ = α * (2 * π) * ‖mirror V X - X‖ := by ring
      _ ≤ d * ‖mirror V X - X‖ := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (by positivity)).mp ha') (norm_nonneg _)
  have hnorm : ‖mirror V X - X‖ = 2 * ⟪X,V⟫ := by
    rw [mirror, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) hp.le)]
  have hgain : d * ‖mirror V X - X‖ ≤ ⟪mirror V X,e⟫ - ⟪X,e⟫ := by
    rw [hnorm, mirror, inner_sub_left, real_inner_smul_left, real_inner_comm e V]
    linarith [mul_le_mul_of_nonneg_right htilt (show 0 ≤ ⟪X,V⟫ from hp.le)]
  have hh : sin (f z') ≤ ⟪mirror V X,e⟫ := by linarith
  have ha'' := arcsin_le_arcsin hh
  unfold X at ha''
  rw [hmirror, arc_height he hz', ← sin_pi_div_two_sub, arcsin_sin, arcsin_sin] at ha''
  all_goals linarith [(hb z' hz').1, (hb z' hz').2, hr.1, hr.2, pi_pos]

end AncientSphere

