module

public import AncientSphere.MixedForm

/-!
# Height variation on the segment in (6.3)

In Lemma 6.5 the upper graph and its first two derivatives are kept fixed
when comparing the endomorphisms at two intermediate heights.
-/

@[expose] public section

noncomputable section

open Set Real

namespace AncientSphere.Graph

variable {w z u g p b k B : ℝ}

def heightCost (B : ℝ) : ℝ := B^5 + B^2 * (1 + B^2)

theorem heightCost_nonneg (hb : 0 < B) : 0 ≤ heightCost B := by
  unfold heightCost
  positivity

private theorem ratio_upper (hb : 0 < B) (hw : 1 ≤ B * sin w) (h : sin w ≤ sin z)
    (hg : 0 ≤ g) : (sin u ^ 2 + g) / (sin z ^ 2 + g) ≤ B^2 := by
  have sw : 0 < sin w := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hb.le
  have sz := sw.trans_le h
  have hz : 1 ≤ B * sin z := hw.trans (mul_le_mul_of_nonneg_left h hb.le)
  have hc : 1 ≤ B := hz.trans (mul_le_of_le_one_right hb.le (sin_le_one _))
  have hs : sin u ^ 2 ≤ 1 := by linarith [sin_sq_add_cos_sq u,sq_nonneg (cos u)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hs,one_le_pow₀ hz (n := 2),
    le_mul_of_one_le_left hg (one_le_pow₀ hc (n := 2))]

private theorem ratio_between (hb : 0 < B) (hw : 1 ≤ B * sin w) (h : sin w ≤ sin z)
    (hwz : w ≤ z) (hg : 0 ≤ g) :
    (sin u ^ 2 + g) / (sin w ^ 2 + g) - (sin u ^ 2 + g) / (sin z ^ 2 + g) ≤ B^4 * (z-w) := by
  have sw : 0 < sin w := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hb.le
  have sz := sw.trans_le h
  have hw' : 0 < sin w ^ 2 + g := by positivity
  have hz' : 0 < sin z ^ 2 + g := by positivity
  have hδ := sub_nonneg.mpr hwz
  have hs : sin z^2 - sin w^2 ≤ z-w := by
    have he : sin z^2 - sin w^2 = sin (z+w) * sin (z-w) := by
      rw [sin_add,sin_sub]
      linear_combination sin w^2 * sin_sq_add_cos_sq z - sin z^2 * sin_sq_add_cos_sq w
    rw [he]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have ht : |sin (z-w)| ≤ |z-w| := abs_sin_le_abs
    rw [abs_of_nonneg hδ] at ht
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans ht
  have hd : 1 ≤ B^2 * (sin w ^ 2 + g) := by
    nlinarith only [one_le_pow₀ hw (n := 2),mul_nonneg (sq_nonneg B) hg]
  have hc : (sin z^2 - sin w^2) / (sin w^2 + g) ≤ B^2 * (z-w) := by
    rw [div_le_iff₀ hw']
    linarith only [hs,mul_le_mul_of_nonneg_right hd hδ]
  have ht := mul_le_mul (ratio_upper (u := u) hb hw h hg) hc
    (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ sw.le h 2)) hw'.le) (sq_nonneg B)
  calc
    _ = (sin u^2 + g) / (sin z^2 + g) * ((sin z^2 - sin w^2) / (sin w^2 + g)) := by
      field_simp
      ring
    _ ≤ _ := ht.trans_eq (by ring)


/-- Variation of the mixed second fundamental form at any two heights
in the segment. Here the denominator is frozen at the lower height. -/
theorem mixedA_between (h0 : 0 < w) (hb : 0 < B) (hw : 1 ≤ B * sin w) (hwz : w ≤ z)
    (hzu : z ≤ u) (hu : u ≤ π/2) (hg : 0 ≤ g) :
    mixedA w u g p b - mixedA z u g p b ≤ heightCost B * (z-w) * denom w g p := by
  have sw : 0 < sin w := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hb.le
  have ss := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hzu.trans hu) hwz
  have sz := sw.trans_le ss
  have hc : cot w ≤ B := by
    rw [cot_eq_cos_div_sin,div_le_iff₀ sw]
    exact (cos_le_one w).trans hw
  have hc0 : 0 ≤ cot w := by
    rw [cot_eq_cos_div_sin]
    exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hwz.trans (hzu.trans hu)⟩) sw.le
  have hδ := sub_nonneg.mpr hwz
  have h1 := mul_le_mul_of_nonneg_right (cot_change hb hw ss hwz)
    (show 0 ≤ sin u^2 + p^2 + (sin u^2 + g) / (sin z^2 + g) * p^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul (ratio_between (u := u) hb hw ss hwz hg) hc hc0 (by positivity)) (sq_nonneg p)
  have hmetric : sin w^2 + p^2 ≤ denom w g p :=
    le_mul_of_one_le_left (by positivity) (factor_one sw hg)
  have h3 : sin u^2 + p^2 + (sin u^2 + g) / (sin z^2 + g) * p^2 ≤
      (1+B^2) * denom w g p := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hmetric (show 0 ≤ 1 + B^2 by positivity))
    have hr := mul_le_mul_of_nonneg_right (ratio_upper (u := u) hb hw ss hg) (sq_nonneg p)
    have hs : sin u ^ 2 ≤ 1 := by linarith [sin_sq_add_cos_sq u,sq_nonneg (cos u)]
    nlinarith only [hs,one_le_pow₀ hw (n := 2),hr,sq_nonneg (sin w)]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg B) hδ)
  have h5 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg (sin w))).trans hmetric)
    (show 0 ≤ B^5 * (z-w) by positivity)
  unfold mixedA heightCost
  linarith only [h1,h2,h4,h5]

/-- Directional comparison for (6.3) at any two heights w ≤ z ≤ u. -/
theorem mixedH_between (h0 : 0 < w) (hb : 0 < B) (hw : 1 ≤ B * sin w) (hwz : w ≤ z)
    (hzu : z ≤ u) (hu : u ≤ π/2) (hg : 0 ≤ g) (hk : 0 ≤ k) (hku : mixedH z u g p b ≤ k) :
    mixedH w u g p b ≤ k + (2*B^2*k+heightCost B)*(z-w) := by
  have sw : 0 < sin w := pos_of_mul_pos_right (zero_lt_one.trans_le hw) hb.le
  have ss := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hzu.trans hu) hwz
  have sz := sw.trans_le ss
  rw [mixedH,div_le_iff₀ (denom_pos _ sz hg)] at hku
  have hd := mul_le_mul_of_nonneg_left (denom_change p hb hw ss hwz hg) hk
  have ha := mixedA_between (p := p) (b := b) h0 hb hw hwz hzu hu hg
  rw [mixedH,div_le_iff₀ (denom_pos _ sw hg)]
  linarith only [hku,hd,ha]

end AncientSphere.Graph

