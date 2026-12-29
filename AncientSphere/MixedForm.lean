module

public import AncientSphere.Rayleigh

/-!
# The mixed second fundamental form in Lemma 6.5

All forms are evaluated on a round unit vector. The scalar g is the squared
norm of the full gradient, p its component in this direction, and b the
second covariant derivative in this direction.
-/

@[expose] public section

noncomputable section

open Set Real

namespace AncientSphere.Graph

/-- The form A(z,u) on page 71. The contraction of g(p,u) with the
gradient in the second term contributes the factor sin² u + g. -/
def mixedA (z u g p b : ℝ) :=
  cot z * (sin u ^ 2 + p ^ 2 + (sin u ^ 2 + g) / (sin z ^ 2 + g) * p ^ 2) - b

/-- The Rayleigh quotient of the endomorphism h(z,u) on page 72.
Here the metric in the denominator is evaluated at z. -/
def mixedH (z u g p b : ℝ) := mixedA z u g p b / denom z g p

/-- The right hand side Φ(z,u) in a principal frame of h(z,u).
The lists of first and second directional derivatives use that frame. -/
def mixedPhi {n : ℕ} (F : (Fin n → ℝ) → ℝ) (z u g : ℝ) (p b : Fin n → ℝ) :=
  -F (fun i => mixedH z u g (p i) (b i)) * slopeFactor z g

variable {w u z g p b c k B : ℝ}

theorem mixedA_diag (hs : 0 < sin u) (hg : 0 ≤ g) :
    mixedA u u g p b = cot u * (sin u ^ 2 + 2*p^2) - b := by
  have hp : 0 < sin u ^ 2 + g := by positivity
  rw [mixedA,div_self hp.ne']
  ring

theorem mixedH_diag (hs : 0 < sin u) (hg : 0 ≤ g) :
    mixedH u u g p b = quotient u g p b := by
  rw [mixedH,mixedA_diag hs hg,quotient]

theorem mixedPhi_diag {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hs : 0 < sin u) (hg : 0 ≤ g)
    (p b : Fin n → ℝ) :
    mixedPhi F u u g p b = -F (fun i => quotient u g (p i) (b i)) * slopeFactor u g := by
  simp only [mixedPhi,mixedH_diag hs hg]

private theorem sin_pos_half (h : 0 < z) (hu : z ≤ π/2) : 0 < sin z :=
  sin_pos_of_pos_of_lt_pi h (by linarith [pi_pos])

private theorem cot_nonneg_half (h : 0 < z) (hu : z ≤ π/2) : 0 ≤ cot z := by
  rw [cot_eq_cos_div_sin]
  exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hu⟩) (sin_pos_half h hu).le

/-- Strict comparison (6.2), including the upper endpoint. The factor
cot z is strictly decreasing. On either side of π/2 the change in
(sin² z + g)⁻¹ has the same effect after multiplication by cot z. -/
theorem eq_6_2_full (hu : u < π) (hg : 0 ≤ g) :
    StrictAntiOn (fun z => mixedA z u g p b) (Ioc 0 u) := by
  intro z hz y hy hzy
  have sz := sin_pos_of_pos_of_lt_pi hz.1 (hz.2.trans_lt hu)
  have sy := sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans_lt hu)
  have su := sin_pos_of_pos_of_lt_pi (hy.1.trans_le hy.2) hu
  have hcot : cot y < cot z := by
    rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,div_lt_div_iff₀ sy sz]
    have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hzy) (by linarith [hy.2,hz.1])
    rw [sin_sub] at h
    linarith
  let G := fun r => sin u ^ 2 + p ^ 2 + (sin u ^ 2 + g) / (sin r ^ 2 + g) * p ^ 2
  have pos (r) : 0 < G r := by unfold G; positivity
  have order (r s : ℝ) (hr : 0 < sin r) (hrs : sin r ≤ sin s) : G s ≤ G r := by
    have hc : (sin u ^ 2 + g) / (sin s ^ 2 + g) ≤ (sin u ^ 2 + g) / (sin r ^ 2 + g) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [pow_le_pow_left₀ hr.le hrs 2])
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have neg (r : ℝ) (hr : π/2 ≤ r) (hr' : r < π) : cot r ≤ 0 := by
    have hm := cot_nonneg_half (sub_pos.mpr hr') (by linarith : π-r ≤ π/2)
    rw [cot_eq_cos_div_sin,cos_pi_sub,sin_pi_sub,neg_div,← cot_eq_cos_div_sin] at hm
    exact neg_nonneg.mp hm
  apply (sub_lt_sub_iff_right b).mpr
  change cot y * G y < cot z * G z
  by_cases h : y ≤ π/2
  · have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hz.1,pi_pos]) h hzy.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (order z y sz hs) (cot_nonneg_half hy.1 h))
      (mul_lt_mul_of_pos_right hcot (pos z))
  rcases le_total z (π/2) with h'|h'
  · have hl := neg y (le_of_not_ge h) (hy.2.trans_lt hu)
    rcases hl.eq_or_lt with he|hl'
    · rw [he,zero_mul]
      exact mul_pos (he ▸ hcot) (pos z)
    · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos hl' (pos y))
        (mul_nonneg (cot_nonneg_half hz.1 h') (pos z).le)
  · have hs := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ π-y by linarith [hy.2,pi_pos])
      (show π-z ≤ π/2 by linarith) (by linarith : π-y ≤ π-z)
    rw [sin_pi_sub,sin_pi_sub] at hs
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hcot (pos y))
      (mul_le_mul_of_nonpos_left (order y z sy hs) (neg z h' (hz.2.trans_lt hu)))

/-- The restriction of (6.2) to the reflected cap. -/
theorem eq_6_2 (hu : u ≤ π/2) (hg : 0 ≤ g) :
    StrictAntiOn (fun z => mixedA z u g p b) (Ioc 0 u) :=
  eq_6_2_full (by linarith [pi_pos]) hg

/-- Admissibility of the mixed endomorphism, including weakly convex
graphs. Strict positivity holds at every interior height z < u. -/
theorem mixedH_positive (h0 : 0 < z) (hzu : z < u) (hu : u ≤ π/2) (hg : 0 ≤ g)
    (hconv : 0 ≤ quotient u g p b) : 0 < mixedH z u g p b := by
  have su := sin_pos_half (h0.trans hzu) hu
  rw [← mixedH_diag su hg,mixedH] at hconv
  have hA := (le_div_iff₀ (denom_pos p su hg)).mp hconv
  rw [zero_mul] at hA
  exact div_pos (hA.trans_lt (eq_6_2 hu hg ⟨h0,hzu.le⟩ ⟨h0.trans hzu,le_rfl⟩ hzu))
    (denom_pos _ (sin_pos_half h0 (hzu.le.trans hu)) hg)


/-- The order of the forms at the two jets at contact. -/
theorem mixed_contact_order (h0 : 0 < w) (hwu : w ≤ u) (hu : u ≤ π/2)
    (hg : 0 ≤ g) (hbc : b ≤ c) :
    quotient w g p c ≤ mixedH w u g p b := by
  have sw := sin_pos_half h0 (hwu.trans hu)
  have ss := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu hwu
  have hs := pow_le_pow_left₀ sw.le ss 2
  have hr : 1 ≤ (sin u ^ 2 + g) / (sin w ^ 2 + g) :=
    (one_le_div (by positivity)).mpr (by linarith)
  have hp := le_mul_of_one_le_left (sq_nonneg p) hr
  rw [quotient,mixedH,mixedA]
  apply div_le_div_of_nonneg_right _ (denom_pos _ sw hg).le
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) (cot_nonneg_half h0 (hwu.trans hu))) hbc

private theorem sine_square_change (hwu : w ≤ u) :
    sin u^2 - sin w^2 ≤ u-w := by
  have h : sin u^2 - sin w^2 = sin (u+w) * sin (u-w) := by
    rw [sin_add,sin_sub]
    linear_combination sin w^2 * sin_sq_add_cos_sq u - sin u^2 * sin_sq_add_cos_sq w
  rw [h]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have hw : |sin (u-w)| ≤ |u-w| := abs_sin_le_abs
  rw [abs_of_nonneg (sub_nonneg.mpr hwu)] at hw
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans hw

private theorem mixed_ratio_change (hb : 0 < B) (hw : 1 ≤ B * sin w) (hwu : w ≤ u)
    (hg : 0 ≤ g) :
    (sin u ^ 2 + g) / (sin w ^ 2 + g) - 1 ≤ B^2 * (u-w) := by
  have sw : 0 < sin w := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hb.le
  have hs : 1 ≤ B^2 * (sin w ^ 2 + g) := by
    nlinarith only [one_le_pow₀ hw (n := 2),mul_nonneg (sq_nonneg B) hg]
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [sine_square_change hwu,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hwu)]

/-- Bound the variation of A in its first height variable. The second
term of A has the same uniform bound as the first after division by
the metric, since p² ≤ sin² w + p². -/
theorem mixedA_change (h0 : 0 < w) (hb : 0 < B) (hw : 1 ≤ B * sin w)
    (hwu : w ≤ u) (hu : u ≤ π/2) (hg : 0 ≤ g) :
    mixedA w u g p b - mixedA u u g p b ≤
      B^2 * (B^2+2) * (u-w) * denom w g p := by
  have sw := sin_pos_half h0 (hwu.trans hu)
  have su := sin_pos_half (h0.trans_le hwu) hu
  have ss := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu hwu
  have hc : cot w ≤ B := by
    rw [cot_eq_cos_div_sin,div_le_iff₀ sw]
    exact (cos_le_one w).trans hw
  have hc' : cot w ≤ B^2 := by
    have hB : 1 ≤ B := hw.trans (mul_le_of_le_one_right hb.le (sin_le_one _))
    exact hc.trans (by nlinarith)
  have hδ := sub_nonneg.mpr hwu
  have h1 := mul_le_mul_of_nonneg_right (cot_change hb hw ss hwu)
    (show 0 ≤ sin u ^ 2 + 2*p^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul (mixed_ratio_change hb hw hwu hg) hc'
      (cot_nonneg_half h0 (hwu.trans hu)) (by positivity)) (sq_nonneg p)
  have hmetric : sin w^2 + p^2 ≤ denom w g p :=
    le_mul_of_one_le_left (by positivity) (factor_one sw hg)
  have h3 : sin u^2 + 2*p^2 + B^2 * p^2 ≤ (B^2+2) * denom w g p := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hmetric (show 0 ≤ B^2 + 2 by positivity))
    nlinarith [sin_le_one u,one_le_pow₀ hw (n := 2)]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg B) hδ)
  rw [mixedA_diag su hg,mixedA]
  linarith only [h1,h2,h4]


/-- The nonnegative part of the mixed quotient is controlled by its
value at the upper endpoint and the first-variable variation. -/
theorem mixedH_change (h0 : 0 < w) (hb : 0 < B) (hw : 1 ≤ B * sin w) (hwu : w ≤ u)
    (hu : u ≤ π/2) (hg : 0 ≤ g) (hk : 0 ≤ k) (hku : quotient u g p b ≤ k) :
    mixedH w u g p b ≤ k + (2*B^2*k+B^2*(B^2+2))*(u-w) := by
  have sw := sin_pos_half h0 (hwu.trans hu)
  have ss := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu hwu
  have su := sw.trans_le ss
  rw [← mixedH_diag su hg,mixedH,div_le_iff₀ (denom_pos _ su hg)] at hku
  have hd := mul_le_mul_of_nonneg_left (denom_change p hb hw ss hwu hg) hk
  have ha := mixedA_change (p := p) (b := b) h0 hb hw hwu hu hg
  rw [mixedH,div_le_iff₀ (denom_pos _ sw hg)]
  linarith only [hku,hd,ha]

/-- At every height in (6.4), the mixed operator stays in the cone of
admissible endomorphisms. At the lower end (6.2) is strict when w < u. -/
theorem mixedH_segment (h0 : 0 < w) (hu : u ≤ π/2) (hg : 0 ≤ g)
    (hconv : 0 ≤ quotient u g p b) (hz : z ∈ Icc w u) :
    0 ≤ mixedH z u g p b ∧ (z < u → 0 < mixedH z u g p b) := by
  have hp := h0.trans_le hz.1
  refine ⟨?_,fun hlt => mixedH_positive hp hlt hu hg hconv⟩
  rcases hz.2.eq_or_lt with rfl|hlt
  · rw [mixedH_diag (sin_pos_half hp hu) hg]
    exact hconv
  · exact (mixedH_positive hp hlt hu hg hconv).le

end AncientSphere.Graph
