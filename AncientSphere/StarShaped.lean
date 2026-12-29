module

public import AncientSphere.Tilt
public import AncientSphere.Backwards

/-!
# Lemma 6.3. Star-shaped reflected hypersurfaces

The distance of the reflected equator from the pole is at least twice
`π/4 - δ₀`. Small caps about the opposite poles remain on opposite sides
of the two reflected parallel spheres. The corresponding cap inclusions
for a convex graph place the pole in the interior of its reflected body.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e x V : E} {δ δ₀ r : ℝ} {K : Set E} {M : Set (E × E)}

/-- Remark 6.1 for a closed hypersurface meeting every meridian. -/
def StarAbout (S : Set E) (e : E) : Prop :=
  e ∉ S ∧ -e ∉ S ∧ ∀ x ∈ equator e, ∃! r : ℝ,
    r ∈ Ioo (0 : ℝ) π ∧ Graph.arc e x r ∈ S

/-- The polar height is measured from the equator. -/
def HeightGraph (K : Set E) (e : E) (f : E → ℝ) : Prop :=
  ∀ x ∈ equator e, ∀ r ∈ Ioo (0 : ℝ) π, Graph.arc e x r ∈ K ↔ r ≤ π/2 - f x

namespace StarAbout

lemma unit_arc (he : ‖e‖ = 1) (hx : x ∈ equator e) (r : ℝ) :
    ‖Graph.arc e x r‖ = 1 := by
  have heX : ⟪e,x⟫ = 0 := by rw [real_inner_comm, hx.2]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Graph.arc, norm_add_sq_real, norm_smul, norm_smul, he, hx.1, mul_one, mul_one,
    real_inner_smul_left, real_inner_smul_right, heX, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  linarith [cos_sq_add_sin_sq r]

lemma cotangent (hr : r ∈ Ioo (0 : ℝ) π) (e x : E) :
    Graph.arc e x r = sin r • (x + cot r • e) := by
  rw [Graph.arc, smul_add, smul_smul, cot_eq_cos_div_sin,
    mul_div_cancel₀ _ (sin_pos_of_mem_Ioo hr).ne', add_comm]

lemma cot_exists (s : ℝ) : ∃ r ∈ Ioo (0 : ℝ) π, cot r = s := by
  refine ⟨π/2 - arctan s,
    ⟨by linarith [arctan_lt_pi_div_two s], by linarith [neg_pi_div_two_lt_arctan s]⟩, ?_⟩
  rw [cot_eq_cos_div_sin, cos_pi_div_two_sub, sin_pi_div_two_sub, ← tan_eq_sin_div_cos,
    tan_arctan]

lemma image_iff (hv : ‖V‖ = 1) {S : Set E} {z : E} :
    z ∈ mirror V '' S ↔ mirror V z ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [mirror_twice _ _ hv]
  · intro hm
    exact ⟨_,hm,mirror_twice _ _ hv⟩


/-- Cauchy–Schwarz on the projection of V to the equatorial plane. -/
theorem equator_estimate (he : ‖e‖ = 1) (hv : ‖V‖ = 1)
    (hδ : 0 ≤ δ) (hδ' : δ < π/4) (hV : ⟪e,V⟫ = -sin δ) (hx : x ∈ equator e) :
    ⟪mirror V x,e⟫ ≤ 2 * sin δ * cos δ := by
  let W := V + sin δ • e
  have hc : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ (by linarith [pi_pos])
  have hw : ‖W‖ = cos δ := by
    apply (sq_eq_sq₀ (norm_nonneg _) hc.le).mp
    unfold W
    rw [norm_add_sq_real, norm_smul, hv, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm e V, hV]
    linarith [sin_sq_add_cos_sq δ]
  have h := (le_abs_self _).trans (abs_real_inner_le_norm x W)
  rw [hx.1, hw, one_mul, show W = V + sin δ • e from rfl, inner_add_right,
    real_inner_smul_right, hx.2, mul_zero, add_zero] at h
  rw [mirror, inner_sub_left, real_inner_smul_left, hx.2, real_inner_comm e V, hV]
  linarith [mul_le_mul_of_nonneg_left h hs]

theorem pole_angle (he : ‖e‖ = 1) (hV : ⟪e,V⟫ = -sin δ) :
    ⟪mirror V e,e⟫ = cos (2 * δ) := by
  rw [mirror, inner_sub_left, real_inner_smul_left, inner_self_one he, real_inner_comm e V,
    hV, cos_two_mul']
  linarith [sin_sq_add_cos_sq δ]

theorem doubled_radius (hδ : 0 ≤ δ₀) (hδ' : δ₀ < π/4) : 0 < π/4 - δ₀ ∧
    2 * (π/4 - δ₀) ≤ π/2 := ⟨sub_pos.mpr hδ', by linarith⟩


/-- The minimum distance in Lemma 6.3 is π/2 − 2δ₀ and is achieved at δ₀. -/
theorem equator_distance (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hδ : 0 ≤ δ₀) (hδ' : δ₀ < π/4) :
    IsLeast {s : ℝ | ∃ (V : E) (δ : ℝ) (z : E), ‖V‖ = 1 ∧ δ ∈ Icc (0 : ℝ) δ₀ ∧
      ⟪e,V⟫ = -sin δ ∧ z ∈ equator e ∧ s = arccos ⟪mirror V z,e⟫}
      (2 * (π/4 - δ₀)) := by
  have hcos : cos (2 * (π/4 - δ₀)) = sin (2 * δ₀) := by
    rw [show 2 * (π/4 - δ₀) = π/2 - 2*δ₀ by ring, cos_pi_div_two_sub]
  have hr := doubled_radius hδ hδ'
  constructor
  · let V := cos δ₀ • x - sin δ₀ • e
    have hv : ‖V‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      unfold V
      rw [norm_sub_sq_real, norm_smul, norm_smul, hx.1, he, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, hx.2]
      linarith [cos_sq_add_sin_sq δ₀]
    have hV : ⟪e,V⟫ = -sin δ₀ := by
      simp [V,inner_sub_right,real_inner_smul_right,real_inner_comm x e,hx.2,he]
    refine ⟨V,δ₀,x,hv,⟨hδ,le_rfl⟩,hV,hx,?_⟩
    have hxV : ⟪x,V⟫ = cos δ₀ := by
      simp [V,inner_sub_right,real_inner_smul_right,hx.2,hx.1]
    have hu : ⟪mirror V x,e⟫ = cos (2 * (π/4 - δ₀)) := by
      rw [hcos, sin_two_mul, mirror, inner_sub_left, real_inner_smul_left, hx.2,
        real_inner_comm e V, hV, hxV]
      ring
    rw [hu,arccos_cos (by linarith [hr.1]) (by linarith [hr.2,pi_pos])]
  · rintro _ ⟨V,δ,z,hv,hθ,hV,hz,rfl⟩
    have h := equator_estimate he hv hθ.1 (hθ.2.trans_lt hδ') hV hz
    rw [← sin_two_mul] at h
    have hh : ⟪mirror V z,e⟫ ≤ cos (2 * (π/4 - δ₀)) := by
      rw [hcos]
      exact h.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1,pi_pos])
        (by linarith) (by linarith [hθ.2]))
    simpa only [arccos_cos (by linarith [hr.1] : 0 ≤ 2 * (π/4 - δ₀))
      (by linarith [hr.2,pi_pos])] using arccos_le_arccos hh


/-- Lemma 6.3(i). -/
theorem reflected_equator (he : ‖e‖ = 1) (hv : ‖V‖ = 1)
    (hδ : 0 ≤ δ) (hδ' : δ < π/4) (hV : ⟪e,V⟫ = -sin δ) :
    StarAbout (mirror V '' equator e) e := by
  have hc : 0 < ⟪mirror V e,e⟫ := by
    rw [pole_angle he hV]
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,hx,h⟩
    have hh := equator_estimate he hv hδ hδ' hV hx
    rw [h, inner_self_one he, ← sin_two_mul] at hh
    have hlt := strictMonoOn_sin (show 2 * δ ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],by linarith⟩) (show π/2 ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],le_rfl⟩) (by linarith)
    rw [sin_pi_div_two] at hlt
    linarith
  · intro hm
    have heq := ((image_iff hv).mp hm).2
    rw [mirror_inner,inner_neg_left,real_inner_comm] at heq
    linarith
  intro x hx
  let c := -⟪x,mirror V e⟫ / ⟪mirror V e,e⟫
  have test (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) π) :
      Graph.arc e x r ∈ mirror V '' equator e ↔ cot r = c := by
    have hs := sin_pos_of_mem_Ioo hr
    rw [image_iff hv]
    simp only [equator, mem_ofPred_eq, mirror_norm _ _ hv, unit_arc he hx, true_and,
      mirror_inner]
    rw [cotangent hr,real_inner_smul_left,inner_add_left,real_inner_smul_left,
      real_inner_comm (mirror V e) e,mul_eq_zero,or_iff_right hs.ne',eq_div_iff hc.ne']
    constructor <;> intro H <;> linarith
  obtain ⟨r,hr,hc'⟩ := cot_exists c
  refine ⟨r,⟨hr,(test _ hr).mpr hc'⟩,?_⟩
  rintro t ⟨ht,hm⟩
  exact cot_strict.injOn ht hr (((test _ ht).mp hm).trans hc'.symm)


private theorem chord (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hr : 0 ≤ r)
    (hr' : r ≤ π/2) (hd : cos r ≤ ⟪x,e⟫) : ‖x-e‖ ≤ r := by
  have hs := sin_le (show 0 ≤ r / 2 by linarith)
  have hn := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ r/2)
    (by linarith [pi_pos])
  have hh : cos r = 1 - 2 * sin (r / 2) ^ 2 := by
    conv_lhs => rw [show r = 2 * (r/2) by ring,cos_two_mul']
    linarith [sin_sq_add_cos_sq (r/2)]
  apply le_of_sq_le_sq _ hr
  rw [norm_sub_sq_real,hx,he]
  nlinarith [pow_le_pow_left₀ hn hs 2]

private theorem separation (he : ‖e‖ = 1)
    (hδ : δ ∈ Icc (0 : ℝ) δ₀) (hδ' : δ₀ < π/4) (hV : ⟪e,V⟫ = -sin δ) :
    π/4 - δ₀ < ⟪mirror V e,e⟫ := by
  let r := π/4 - δ₀
  obtain ⟨hr,hr'⟩ := doubled_radius (hδ.1.trans hδ.2) hδ'
  have hs : r < sin (2 * r) := by
    apply lt_of_lt_of_le _ (mul_le_sin (by linarith) hr')
    rw [div_mul_eq_mul_div,lt_div_iff₀ pi_pos]
    unfold r
    nlinarith [pi_lt_four]
  rw [pole_angle he hV]
  rw [show 2 * r = π/2 - 2 * δ₀ by unfold r; ring, sin_pi_div_two_sub] at hs
  exact hs.trans_le (cos_le_cos_of_nonneg_of_le_pi (by linarith [hδ.1])
    (by linarith [pi_pos]) (by linarith [hδ.2]))


/-- The barriers at heights ±ε. For ε = 0 the caps of radius r lie
on opposite sides of the reflected equator. For 0 ≤ ε ≤ r/2 one can
use the caps of radius r/2 about e and −e. -/
theorem cap_barriers (he : ‖e‖ = 1) (hv : ‖V‖ = 1)
    (hδ : δ ∈ Icc (0 : ℝ) δ₀) (hδ' : δ₀ < π/4) (hV : ⟪e,V⟫ = -sin δ)
    {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) (hsmall : ε + s ≤ π/4 - δ₀)
    (hx : ‖x‖ = 1) :
    (cos s ≤ ⟪x,e⟫ → sin ε < ⟪mirror V x,e⟫) ∧
    (cos s ≤ ⟪x,-e⟫ → ⟪mirror V x,e⟫ < -sin ε) := by
  have hh (z : E) (hz : ‖z‖ = 1) (hd : cos s ≤ ⟪z,e⟫) :
      sin ε < ⟪mirror V z,e⟫ := by
    have hr := separation he hδ hδ' hV
    have hdist := chord he hz hs (by linarith [hδ.1,hδ.2,pi_pos]) hd
    have h := (le_abs_self _).trans (abs_real_inner_le_norm (e-z) (mirror V e))
    rw [inner_sub_left,mirror_norm V e hv,he,mul_one,norm_sub_rev,real_inner_comm (mirror V e) e] at h
    rw [mirror_inner]
    linarith [sin_le hε]
  refine ⟨hh x hx, fun hd => ?_⟩
  have h := hh (-x) (by rwa [norm_neg]) (by rwa [inner_neg_left, ← inner_neg_right])
  rw [mirror_inner,inner_neg_left] at h
  rw [mirror_inner]
  linarith

end StarAbout


namespace HeightGraph

variable {f : E → ℝ}

/-- Passage from the homogeneous meridian coordinate to the height graph. -/
theorem of_cot (bd : Body K M)
    (hr : ∀ x ∈ equator e, π/2 - f x ∈ Ioo (0 : ℝ) π)
    (h : ∀ x ∈ equator e, ∀ s : ℝ, x + s • e ∈ K ↔ cot (π/2 - f x) ≤ s) :
    HeightGraph K e f := by
  intro x hx r hr'
  have hs := sin_pos_of_mem_Ioo hr'
  rw [StarAbout.cotangent hr', ← cot_order (hr x hx) hr', ← h x hx]
  refine ⟨fun hm => ?_, fun hm => bd.scale hm hs.le⟩
  have hh := bd.scale hm (inv_pos.mpr hs).le
  rwa [inv_smul_smul₀ hs.ne'] at hh

theorem to_arc (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (hxe : x ≠ e) (hxe' : x ≠ -e) :
    ∃ z ∈ equator e, ∃ r ∈ Ioo (0 : ℝ) π, cos r = ⟪x,e⟫ ∧ Graph.arc e z r = x := by
  have h₁ : ⟪x,e⟫ < 1 := by
    have hh := sq_pos_of_pos (norm_sub_pos_iff.mpr hxe)
    rw [norm_sub_sq_real,hx,he] at hh
    linarith
  have h₂ : -1 < ⟪x,e⟫ := by
    have hh := sq_pos_of_pos (norm_sub_pos_iff.mpr hxe')
    rw [sub_neg_eq_add,norm_add_sq_real,hx,he] at hh
    linarith
  let r := arccos ⟪x,e⟫
  have hr : r ∈ Ioo (0 : ℝ) π := ⟨arccos_pos.mpr h₁,arccos_lt_pi.mpr h₂⟩
  have hs := sin_pos_of_mem_Ioo hr
  have hc : cos r = ⟪x,e⟫ := cos_arccos h₂.le h₁.le
  let z := (sin r)⁻¹ • (x - cos r • e)
  have hn : ‖x - cos r • e‖ = sin r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hx,he,mul_one,Real.norm_eq_abs,
      sq_abs,← hc]
    linarith [sin_sq_add_cos_sq r]
  refine ⟨z,⟨?_,?_⟩,r,hr,hc,?_⟩
  · unfold z
    rw [norm_smul,hn,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hs.ne']
  · simp [z,inner_sub_left,real_inner_smul_left,hc,he]
  · unfold z
    rw [Graph.arc,smul_inv_smul₀ hs.ne']
    abel


private theorem no_antipode (bd : Body K M) (hi : HasPole M e) : -e ∉ K := by
  intro hk
  have hempty (p : E × E) (hp : p ∈ M) : False := by
    have hh := (bd.supports p hp).2 _ hk
    rw [inner_neg_left] at hh
    linarith [hi p hp]
  obtain ⟨m,hm⟩ := bd.proper
  have hh := hm.2 (-m) (bd.closedHull _ (fun p hp => (hempty p hp).elim))
  rw [inner_neg_left,inner_self_one hm.1] at hh
  linarith

theorem between_caps (bd : Body K M) (he : ‖e‖ = 1) (hi : HasPole M e)
    (hg : HeightGraph K e f) {c : ℝ} (hc : 0 ≤ c) (hc' : c < π/2)
    (hb : ∀ z ∈ equator e, |f z| ≤ c) (hx : ‖x‖ = 1) :
    (sin c < ⟪x,e⟫ → x ∈ K) ∧ (⟪x,e⟫ < -sin c → x ∉ K) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hc (by linarith [pi_pos])
  by_cases h : x = e
  · subst x
    rw [inner_self_one he]
    exact ⟨fun _ => bd.closedHull _ (fun p hp => (hi p hp).le), by intro hlt; linarith⟩
  by_cases h' : x = -e
  · subst x
    rw [inner_neg_left,inner_self_one he]
    exact ⟨by intro hlt; linarith, fun _ => no_antipode bd hi⟩
  obtain ⟨z,hz,r,hr,hcos,hx'⟩ := to_arc he hx h h'
  have hb' := abs_le.mp (hb z hz)
  rw [← hcos,← hx',hg z hz r hr]
  constructor
  · intro hm
    by_contra! hcon
    have hle := cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ π/2 - c by linarith) hr.2.le (show π/2 - c ≤ r by linarith)
    rw [cos_pi_div_two_sub] at hle
    linarith
  · intro hm hcon
    have hle := cos_le_cos_of_nonneg_of_le_pi hr.1.le
      (show π/2 - (-c) ≤ π by linarith) (show r ≤ π/2 - (-c) by linarith)
    rw [cos_pi_div_two_sub,sin_neg] at hle
    linarith


/-- Strict separation from the parallel hyperspheres implies strict separation
from the boundary of the enclosed body. -/
theorem cap_interiors (bd : Body K M) (he : ‖e‖ = 1) (hi : HasPole M e)
    (hg : HeightGraph K e f) {c : ℝ} (hc : 0 ≤ c) (hc' : c < π/2)
    (hb : ∀ z ∈ equator e, |f z| ≤ c) (hx : ‖x‖ = 1) :
    (sin c < ⟪x,e⟫ → x ∈ interior K) ∧ (⟪x,e⟫ < -sin c → x ∈ interior Kᶜ) := by
  constructor
  · intro hh
    let S := {w : E | sin c * ‖w‖ < ⟪w,e⟫}
    have ho : IsOpen S := isOpen_lt (by fun_prop) (by fun_prop)
    have hmem : x ∈ S := by simpa [S,hx] using hh
    refine interior_maximal (show S ⊆ K from ?_) ho hmem
    intro w hw
    change sin c * ‖w‖ < ⟪w,e⟫ at hw
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; simp [h] at hw)
    have hn : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul,hw'.ne']
    have h := (hg.between_caps bd he hi hc hc' hb hn).1 (by
      rwa [real_inner_smul_left,inv_mul_eq_div,lt_div_iff₀ hw'])
    have hk := bd.scale h hw'.le
    rwa [smul_inv_smul₀ hw'.ne'] at hk

  · intro hh
    let S := {w : E | ⟪w,e⟫ < -sin c * ‖w‖}
    have ho : IsOpen S := isOpen_lt (by fun_prop) (by fun_prop)
    have hmem : x ∈ S := by simpa [S,hx] using hh
    refine interior_maximal (show S ⊆ Kᶜ from ?_) ho hmem
    intro w hw
    change ⟪w,e⟫ < -sin c * ‖w‖ at hw
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; simp [h] at hw)
    have hn : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul,hw'.ne']
    exact fun hk => (hg.between_caps bd he hi hc hc' hb hn).2 (by
      rwa [real_inner_smul_left,inv_mul_eq_div,div_lt_iff₀ hw'])
      (bd.scale hk (inv_pos.mpr hw').le)

end HeightGraph

lemma interior_polar_positive {x m : E} (hx : x ∈ interior K) (hm : m ∈ polar K) :
    0 < ⟪x,m⟫ := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have he : x - (ε/2) • m ∈ K := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,
      norm_smul,hm.1,mul_one,Real.norm_of_nonneg (by positivity)]
    linarith
  have hh := hm.2 _ he
  rw [inner_sub_left,real_inner_smul_left,inner_self_one hm.1] at hh
  linarith


variable {f : E → ℝ}

/-- The two small closed caps in the proof of Lemma 6.3(ii). -/
theorem reflected_caps (bd : Body K M) (he : ‖e‖ = 1) (hi : HasPole M e)
    (hv : ‖V‖ = 1) (hδ : δ ∈ Icc (0 : ℝ) δ₀) (hδ' : δ₀ < π/4) (hV : ⟪e,V⟫ = -sin δ)
    (hg : HeightGraph K e f) (hb : ∀ z ∈ equator e, |f z| ≤ (π/4 - δ₀)/2)
    (x : E) (hx : ‖x‖ = 1) :
    (cos ((π/4 - δ₀)/2) ≤ ⟪x,e⟫ → mirror V x ∈ interior K) ∧
    (cos ((π/4 - δ₀)/2) ≤ ⟪x,-e⟫ → mirror V x ∈ interior Kᶜ) := by
  have hc : 0 ≤ (π/4 - δ₀)/2 := by linarith
  have hc' : (π/4 - δ₀)/2 < π/2 := by linarith [hδ.1,hδ.2,pi_pos]
  have h := StarAbout.cap_barriers he hv hδ hδ' hV hc hc (by linarith) hx
  have h' := hg.cap_interiors bd he hi hc hc' hb ((mirror_norm V x hv).trans hx)
  exact ⟨h'.1 ∘ h.1,h'.2 ∘ h.2⟩

theorem reflected_pole (bd : Body K M) (he : ‖e‖ = 1) (hi : HasPole M e)
    (hv : ‖V‖ = 1) (hδ : δ ∈ Icc (0 : ℝ) δ₀) (hδ' : δ₀ < π/4) (hV : ⟪e,V⟫ = -sin δ)
    (hg : HeightGraph K e f) (hb : ∀ z ∈ equator e, |f z| ≤ (π/4 - δ₀)/2) :
    mirror V e ∈ interior K :=
  (reflected_caps bd he hi hv hδ hδ' hV hg hb e he).1
    (by rw [inner_self_one he]; exact cos_le_one _)


/-- The uniform cap bound for 0 ≤ δ ≤ π/8 used in Lemma 6.5. -/
theorem lemma_6_3_small (bd : Body K M) (he : ‖e‖ = 1) (hi : HasPole M e)
    (hv : ‖V‖ = 1) (hne : ⟪e,V⟫ ≤ 0) (hang : -⟪e,V⟫ ≤ sin (π/8))
    (hg : HeightGraph K e f) (hb : ∀ x ∈ equator e, |f x| ≤ π/16) :
    ∀ m ∈ polar K, 0 < ⟪mirror V e,m⟫ := by
  let δ := arcsin (-⟪e,V⟫)
  have h₁ : 0 ≤ δ := arcsin_nonneg.mpr (by linarith)
  have h₂ : δ ≤ π/8 := by
    have hh := arcsin_le_arcsin hang
    rw [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at hh
    exact hh
  have hV : ⟪e,V⟫ = -sin δ := by
    unfold δ
    rw [sin_arcsin (by linarith) (hang.trans (sin_le_one _)), neg_neg]
  have h := reflected_pole bd he hi hv (δ₀ := π/8) ⟨h₁,h₂⟩ (by linarith [pi_pos]) hV hg
    (by rw [show (π/4 - π/8)/2 = π/16 by ring]; exact hb)
  exact fun _ hm => interior_polar_positive h hm


namespace StarAbout

private theorem normal_exists (bd : Body K M) : M.Nonempty := by
  by_contra h
  obtain ⟨m,hm⟩ := bd.proper
  have hh := hm.2 (-m) (bd.closedHull _ (fun p hp => (h ⟨p,hp⟩).elim))
  rw [inner_neg_left,inner_self_one hm.1] at hh
  linarith

/-- An interior pole permits exactly one point of support on each meridian. -/
theorem meridian (bd : Body K M) (hc : IsCompact M)
    (hi : HasPole M e) (x : E) :
    ∃ c : ℝ, (∀ s : ℝ, x + s • e ∈ K ↔ c ≤ s) ∧
      ∀ s : ℝ, (x + s • e ∈ K ∧ ∃ p ∈ M, ⟪x + s • e,p.2⟫ = 0) ↔ s = c := by
  let f := fun p : E × E => -⟪x,p.2⟫ / ⟪e,p.2⟫
  have hcont : ContinuousOn f M := by
    unfold f
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => (hi p hp).ne')
  obtain ⟨m, hm, hmax⟩ := hc.exists_isMaxOn (normal_exists bd) hcont
  have htest (s : ℝ) (p : E × E) (hp : p ∈ M) :
      0 ≤ ⟪x + s • e,p.2⟫ ↔ f p ≤ s := by
    unfold f
    rw [inner_add_left, real_inner_smul_left, div_le_iff₀ (hi p hp)]
    constructor <;> intro H <;> linarith
  have hmem (s : ℝ) : x + s • e ∈ K ↔ f m ≤ s := by
    refine ⟨fun hk => (htest _ _ hm).mp ((bd.supports _ hm).2 _ hk), fun hl => ?_⟩
    exact bd.closedHull _ fun p hp => (htest _ p hp).mpr ((hmax hp).trans hl)
  refine ⟨f m,hmem,fun s => ?_⟩
  constructor
  · rintro ⟨hk,p,hp,hz⟩
    have eq : f p = s := by
      unfold f
      rw [inner_add_left, real_inner_smul_left] at hz
      rw [div_eq_iff (hi p hp).ne']
      linarith
    exact le_antisymm (eq ▸ hmax hp) ((hmem s).mp hk)
  · rintro rfl
    refine ⟨(hmem _).mpr le_rfl,m,hm,?_⟩
    rw [inner_add_left,real_inner_smul_left,show f m = _ from rfl,div_mul_cancel₀ _ (hi _ hm).ne']
    ring


theorem reflected_of_pole (bd : Body K M) (hc : IsCompact M)
    (cov : Covers K M) (ho : ∀ p ∈ M, ⟪p.1,p.2⟫ = 0)
    (he : ‖e‖ = 1) (hv : ‖V‖ = 1) (hi : HasPole M (mirror V e)) :
    StarAbout (mirror V '' (Prod.fst '' M)) e := by
  let L := reflecting V hv
  have hL : HasPole M (L e) := hi
  refine ⟨?_,?_,?_⟩
  · intro hm
    obtain ⟨p,hp,hpe⟩ := (image_iff hv).mp hm
    have hz := ho p hp
    rw [hpe] at hz
    exact (hi p hp).ne' hz
  · intro hm
    obtain ⟨p,hp,hpe⟩ := (image_iff hv).mp hm
    have hz := ho p hp
    change p.1 = L (-e) at hpe
    rw [hpe,map_neg,inner_neg_left] at hz
    linarith [hL p hp]
  intro x hx
  obtain ⟨c,_,hb⟩ := meridian bd hc hL (L x)
  have heq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) π) :
      L (Graph.arc e x r) = sin r • (L x + cot r • L e) := by
    rw [cotangent hr, map_smul,map_add,map_smul]
  obtain ⟨r,hr,hc'⟩ := cot_exists c
  refine ⟨r,⟨hr,?_⟩,?_⟩
  · rw [image_iff hv]
    change L (Graph.arc e x r) ∈ Prod.fst '' M
    obtain ⟨hk,p,hp,hz⟩ := (hb _).mpr hc'
    apply cov
    · rw [heq r hr]
      exact bd.scale hk (sin_pos_of_mem_Ioo hr).le
    · rw [L.norm_map,unit_arc he hx]
    · refine ⟨p.2,bd.supports p hp,?_⟩
      rw [heq r hr,real_inner_smul_left,hz,mul_zero]
  · rintro s ⟨hs,hm⟩
    obtain ⟨p,hp,hp'⟩ := (image_iff hv).mp hm
    change p.1 = L (Graph.arc e x s) at hp'
    rw [heq s hs] at hp'
    apply cot_strict.injOn hs hr
    rw [hc',← hb]
    have hs' := sin_pos_of_mem_Ioo hs
    constructor
    · have hk := bd.boundary p hp
      rw [hp'] at hk
      have hh := bd.scale hk (inv_pos.mpr hs').le
      rwa [inv_smul_smul₀ hs'.ne'] at hh
    · refine ⟨p,hp,?_⟩
      have hz := ho p hp
      rw [hp',real_inner_smul_left] at hz
      exact (mul_eq_zero.mp hz).resolve_left hs'.ne'

end StarAbout

/-- Lemma 6.3(i). -/
theorem lemma_6_3_i (he : ‖e‖ = 1) (hv : ‖V‖ = 1)
    (hδ : δ ∈ Icc (0 : ℝ) δ₀) (hδ' : δ₀ < π/4) (hV : ⟪e,V⟫ = -sin δ) :
    StarAbout (mirror V '' equator e) e :=
  StarAbout.reflected_equator he hv hδ.1 (hδ.2.trans_lt hδ') hV

/-- Lemma 6.3(ii). The constant depends only on the inclination bound. -/
theorem lemma_6_3_ii (hδ₀ : 0 ≤ δ₀) (hδ' : δ₀ < π/4) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (e V : E) (δ : ℝ), ‖e‖ = 1 → ‖V‖ = 1 → δ ∈ Icc (0 : ℝ) δ₀ → ⟪e,V⟫ = -sin δ →
    ∀ (K : Set E) (M : Set (E × E)) (f : E → ℝ),
      Body K M → IsCompact M → Covers K M → (∀ p ∈ M, ⟪p.1,p.2⟫ = 0) →
      HasPole M e → HeightGraph K e f → (∀ z ∈ equator e, |f z| ≤ c) →
      mirror V e ∈ interior K ∧ HasPole M (mirror V e) ∧
      StarAbout (mirror V '' (Prod.fst '' M)) e := by
  refine ⟨(π/4 - δ₀)/2, half_pos (StarAbout.doubled_radius hδ₀ hδ').1, ?_⟩
  intro e V δ he hv hδ hV K M f bd hc cov ho hi hg hb
  have hh := reflected_pole bd he hi hv hδ hδ' hV hg hb
  have hp : HasPole M (mirror V e) :=
    fun p h => interior_polar_positive hh (bd.supports p h)
  exact ⟨hh,hp,StarAbout.reflected_of_pole bd hc cov ho he hv hp⟩

end AncientSphere

