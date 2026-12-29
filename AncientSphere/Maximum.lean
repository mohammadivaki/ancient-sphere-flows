module

public import Mathlib

/-!
# Maximum principles

Bryan, Ivaki and Scheuer, *On the classification of ancient solutions to
curvature flows on the sphere*, §§4 and 6.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped BigOperators

namespace AncientSphere.Pinching

/-- At the right endpoint of a time interval a maximum gives a
nonnegative left derivative. -/
theorem derivative_at_maximum {f : ℝ → ℝ} {s r d : ℝ}
    (hs : s < r) (hd : HasDerivAt f d r) (h : ∀ t ∈ Icc s r, f t ≤ f r) :
    0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Ioo_mem_nhdsLT hs] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h t ⟨ht.1.le, ht.2.le⟩))
    (sub_nonpos.mpr ht.2.le)

variable {X : Type*} [TopologicalSpace X]

/-- Comparison on a compact, possibly moving, domain. At a positive spatial
maximum the point must remain in the domain for a short interval to the left. -/
theorem positive_maximum_principle_on {s t a M : ℝ} {D : Set (ℝ × X)}
    (hD : IsCompact D) (hslab : ∀ p ∈ D, p.1 ∈ Icc s t) (hM : 0 ≤ M)
    (w : ℝ → X → ℝ) (hc : ContinuousOn (fun p : ℝ × X => w p.1 p.2) D)
    (hi : ∀ x, (s,x) ∈ D → w s x ≤ M)
    (he : ∀ r ∈ Ioc s t, ∀ x, (r,x) ∈ D → 0 < w r x →
      (∀ y, (r,y) ∈ D → w r y ≤ w r x) →
      (∃ q < r, ∀ z ∈ Icc q r, (z,x) ∈ D) ∧
        ∃ d, HasDerivAt (fun z => w z x) d r ∧ d ≤ -a * w r x)
    (x : X) (hx : (t,x) ∈ D) :
    w t x ≤ Real.exp (-a * (t - s)) * M := by
  suffices hh : Real.exp (a*t) * w t x ≤ Real.exp (a*s) * M by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (a*t))
    rw [← mul_assoc, ← Real.exp_add, show a*t + -a*(t-s) = a*s by ring]
    exact hh
  by_contra! h
  have hn : 0 < Real.exp (a*t) * w t x - Real.exp (a*s) * M := sub_pos.mpr h
  have hst : s ≤ t := (hslab _ hx).1
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε * (t-s) < Real.exp (a*t) * w t x - Real.exp (a*s) * M := by
    have H : 0 < t-s+1 := by linarith
    refine ⟨_ / (t-s+1), div_pos hn H, ?_⟩
    exact (mul_lt_mul_of_pos_left (show t-s < t-s+1 by linarith)
      (div_pos hn H)).trans_eq (div_mul_cancel₀ _ H.ne')
  let B : ℝ × X → ℝ := fun p => Real.exp (a*p.1) * w p.1 p.2 - ε*(p.1-s)
  have hc' : ContinuousOn B D :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      hc).sub (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  obtain ⟨⟨r,y⟩, hmem, hb⟩ := hD.exists_isMaxOn ⟨(t,x), hx⟩ hc'
  obtain ⟨hs,ht⟩ := hslab _ hmem
  have hu : Real.exp (a*s) * M < B (r,y) := by
    apply lt_of_lt_of_le _ (hb hx)
    dsimp [B]
    linarith
  change s ≤ r at hs
  change r ≤ t at ht
  have hr : s < r := by
    refine hs.lt_of_ne ?_
    rintro rfl
    simp only [B, sub_self, mul_zero, sub_zero] at hu
    exact hu.not_ge (mul_le_mul_of_nonneg_left (hi y hmem) (Real.exp_pos _).le)
  have hw : 0 < w r y := by
    have h' := (mul_nonneg (Real.exp_pos _).le hM).trans_lt hu
    have : 0 < Real.exp (a*r) * w r y :=
      lt_of_lt_of_le h' (sub_le_self _ (mul_nonneg hε.le (sub_nonneg.mpr hs)))
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  have hwy : ∀ z, (r,z) ∈ D → w r z ≤ w r y := by
    intro z hz
    have h' := hb hz
    dsimp [B] at h'
    exact le_of_mul_le_mul_left (sub_le_sub_iff_right _ |>.mp h') (Real.exp_pos _)
  obtain ⟨⟨q,hq,hq'⟩,d,hd,hd'⟩ := he r ⟨hr,ht⟩ y hmem hw hwy
  have hdB : HasDerivAt (fun z => B (z,y))
      (Real.exp (a*r) * (a*1) * w r y + Real.exp (a*r) * d - ε*1) r :=
    ((((hasDerivAt_id' r).const_mul a).exp).mul hd).sub
      (((hasDerivAt_id' r).sub_const s).const_mul ε)
  have hnB := derivative_at_maximum hq hdB fun z hz => hb (hq' z hz)
  linarith [mul_le_mul_of_nonneg_left hd' (Real.exp_pos (a*r)).le]


variable [CompactSpace X]

theorem positive_maximum_principle {s t a M : ℝ} (hst : s ≤ t) (hM : 0 ≤ M)
    (w : ℝ → X → ℝ)
    (hc : ContinuousOn (fun p : ℝ × X => w p.1 p.2) (Icc s t ×ˢ Set.univ))
    (hi : ∀ x, w s x ≤ M)
    (he : ∀ r ∈ Ioc s t, ∀ x, 0 < w r x → (∀ y, w r y ≤ w r x) →
      ∃ d, HasDerivAt (fun z => w z x) d r ∧ d ≤ -a * w r x) (x : X) :
    w t x ≤ Real.exp (-a * (t - s)) * M := by
  refine positive_maximum_principle_on (isCompact_Icc.prod isCompact_univ)
    (fun p hp => hp.1) hM w hc (fun z _ => hi z) ?_ x ⟨⟨hst,le_rfl⟩,mem_univ _⟩
  intro r hr z _ hz hm
  refine ⟨⟨s,hr.1,fun u hu => ⟨⟨hu.1,hu.2.trans hr.2⟩,mem_univ _⟩⟩,
    he r hr z hz fun y => hm y ⟨⟨hr.1.le,hr.2⟩,mem_univ _⟩⟩

/-- Letting the initial time tend to minus infinity removes any bounded
initial error. -/
theorem ancient_maximum_principle {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (w : ℝ → X → ℝ)
    (hc : ContinuousOn (fun p : ℝ × X => w p.1 p.2) (Iio 0 ×ˢ Set.univ))
    (hi : ∀ s < 0, ∀ x, w s x ≤ M)
    (he : ∀ r < 0, ∀ x, 0 < w r x → (∀ y, w r y ≤ w r x) →
      ∃ d, HasDerivAt (fun z => w z x) d r ∧ d ≤ -a * w r x)
    {t : ℝ} (ht : t < 0) (x : X) :
    w t x ≤ 0 := by
  have he' : Tendsto (fun s : ℝ => Real.exp (a*s)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos ha).mpr tendsto_id)
  have he'' := ((he'.const_mul (Real.exp (-a*t))).mul_const M)
  rw [mul_zero,zero_mul] at he''
  apply ge_of_tendsto he''
  filter_upwards [eventually_le_atBot t] with s hs
  have hd : Icc s t ×ˢ (Set.univ : Set X) ⊆ Iio 0 ×ˢ Set.univ :=
    fun p hp => ⟨lt_of_le_of_lt hp.1.2 ht,hp.2⟩
  rw [← Real.exp_add, show -a*t + a*s = -a*(t-s) by ring]
  exact positive_maximum_principle hs hM w (hc.mono hd)
    (hi s (lt_of_le_of_lt hs ht)) (fun r hr => he r (lt_of_le_of_lt hr.2 ht)) x

end AncientSphere.Pinching
