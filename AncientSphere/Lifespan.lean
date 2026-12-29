module

public import AncientSphere.Round

/-!
# Barrier comparison, maximal lifespan and the backward curvature estimate

The comparison argument works with distances from a fixed centre. The distance
need only have a time derivative at a spatial extremum in the open hemisphere.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace AncientSphere.Round

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {F : ℝ → ℝ} {a b u : ℝ}

/-- A first contact with zero on a compact space is impossible if every such
contact would have strictly negative time derivative. -/
theorem first_contact {g : ℝ → X → ℝ}
    (hc : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ))
    (h0 : ∀ x, g a x < 0)
    (hd : ∀ t ∈ Ioc a b, ∀ x, g t x = 0 → (∀ y, g t y ≤ 0) →
      ∃ v, HasDerivAt (fun s => g s x) v t ∧ v < 0) :
    ∀ t ∈ Icc a b, ∀ x, g t x < 0 := by
  let S := {p : ℝ × X | p ∈ Icc a b ×ˢ (univ : Set X) ∧ 0 ≤ g p.1 p.2}
  have hclosed : IsClosed S :=
    (isClosed_Icc.prod isClosed_univ).isClosed_le continuousOn_const hc
  have hcomp : IsCompact S :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset hclosed fun _ hp => hp.1
  intro t ht x
  by_contra! hbad
  obtain ⟨⟨s, y⟩, hs, hmin⟩ := hcomp.exists_isMinOn
    (show S.Nonempty from ⟨⟨t, x⟩, ⟨ht, mem_univ _⟩, hbad⟩) continuous_fst.continuousOn
  have hsy : 0 ≤ g s y := hs.2
  have has : a < s := hs.1.1.1.lt_of_ne (by rintro rfl; exact (h0 y).not_ge hsy)
  have hsb : s ≤ b := hs.1.1.2
  have hprev : ∀ z, ∀ᶠ v in 𝓝[<] s, g v z < 0 := by
    intro z
    filter_upwards [Ioo_mem_nhdsLT has] with v hv
    by_contra! hgz
    exact hv.2.not_ge (hmin (show (v,z) ∈ S from
      ⟨⟨⟨hv.1.le, hv.2.le.trans hsb⟩, mem_univ _⟩, hgz⟩))
  have hall : ∀ z, g s z ≤ 0 := by
    intro z
    have hc' : ContinuousOn (fun v => g v z) (Icc a b) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hv => ⟨hv, mem_univ z⟩)
    have hlim : Tendsto (fun v => g v z) (𝓝[<] s) (𝓝 (g s z)) :=
      (hc' s ⟨has.le, hsb⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT has) (fun _ hv => ⟨hv.1.le, hv.2.le.trans hsb⟩))
    exact le_of_tendsto hlim ((hprev z).mono fun _ hv => hv.le)
  obtain ⟨v, hdv, hv⟩ := hd s ⟨has, hsb⟩ y (le_antisymm (hall y) hsy) hall
  apply hv.not_ge
  apply ge_of_tendsto (hdv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s))
  filter_upwards [hprev y, self_mem_nhdsWithin] with w hw hws
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hw.le.trans hsy)) (sub_nonpos.mpr (le_of_lt hws))


/-- A signed comparison combines the outer and inner spherical barriers. The
time change gives a strict supersolution or subsolution, respectively. -/
private theorem signed_compare (h : Speed F) (hab : a ≤ b)
    {d : ℝ → X → ℝ} (hc : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ))
    (hu : u ∈ times F) (hb : u + (b - a) < 0)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (h0 : ∀ x, σ * d a x ≤ σ * radius F u)
    (hd : ∀ t ∈ Ioc a b, ∀ x, (∀ y, σ * d t y ≤ σ * d t x) →
      d t x ∈ Ioo (0 : ℝ) (π / 2) →
      ∃ v, HasDerivAt (fun s => d s x) v t ∧ σ * v ≤ σ * (-F (cot (d t x)))) :
    ∀ x, σ * d b x ≤ σ * radius F (u + (b - a)) := by
  let τ := fun (ε t : ℝ) => u + (t - a) - σ * ε * (t - a + 1)
  have htend : ∀ t, Tendsto (fun ε => τ ε t) (𝓝[>] 0) (𝓝 (u + (t - a))) := by
    intro t
    have he : τ 0 t = u + (t - a) := by simp [τ]
    rw [← he]
    exact (show Continuous (fun ε => τ ε t) by unfold τ; fun_prop).continuousWithinAt
  have hbe : u + (b - a) ∈ times F := times_mono hu (by linarith) hb
  intro x
  apply ge_of_tendsto ((h.radius_cont hbe).tendsto.comp (htend b) |>.const_mul σ)
  have hta : ∀ᶠ ε in 𝓝[>] (0:ℝ), τ ε a ∈ times F := by
    exact (htend a).eventually ((times_open F).eventually_mem (by simpa using hu))
  have htb := (htend b).eventually ((times_open F).eventually_mem hbe)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num), hta, htb] with ε hε haε hbε
  have hm : Monotone (τ ε) := by
    intro v w hvw
    have hp : 0 < 1 - σ * ε := by rcases hs with rfl | rfl <;> linarith [hε.1, hε.2]
    unfold τ
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hvw)]
  have he : ∀ t ∈ Icc a b, τ ε t ∈ times F := fun _ ht =>
    times_mono haε (hm ht.1) ((hm ht.2).trans_lt hbε.1)
  have hder : ∀ t ∈ Icc a b, HasDerivAt (fun s => radius F (τ ε s))
      ((-F (cot (radius F (τ ε t)))) * (1 - σ * ε)) t := by
    intro t ht
    have htτ : HasDerivAt (τ ε) (1 - σ * ε) t := by
      simpa only [one_mul, mul_one, Pi.sub_def, τ] using
        (((hasDerivAt_id' t).sub_const a).const_add u).sub
          ((((hasDerivAt_id' t).sub_const a).add_const 1).const_mul (σ * ε))
    exact (h.radius_deriv (he t ht)).comp t htτ
  let g := fun t x => σ * (d t x - radius F (τ ε t))
  have hcont : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ univ) := by
    have hcr : ContinuousOn (fun t => radius F (τ ε t)) (Icc a b) :=
      fun t ht => (hder t ht).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hc.sub
      (hcr.comp continuous_fst.continuousOn fun _ hp => hp.1))
  have hi : ∀ z, g a z < 0 := by
    intro z
    unfold g
    specialize h0 z
    rcases hs with rfl | rfl
    · have hlt : τ ε a < u := by unfold τ; linarith [hε.1]
      linarith [h.radius_anti haε hu hlt]
    · have hlt : u < τ ε a := by unfold τ; linarith [hε.1]
      linarith [h.radius_anti hu haε hlt]
  have hcontact : ∀ t ∈ Ioc a b, ∀ z, g t z = 0 → (∀ y, g t y ≤ 0) →
      ∃ v, HasDerivAt (fun s => g s z) v t ∧ v < 0 := by
    intro t ht z hz hall
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hs0 : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have heq : d t z = radius F (τ ε t) := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs0)
    have hr : d t z ∈ Ioo (0 : ℝ) (π / 2) := heq.symm ▸ (h.radius_spec (he t ht')).1
    have hmax : ∀ y, σ * d t y ≤ σ * d t z := by
      intro y
      specialize hall y
      unfold g at hall
      rw [heq]
      linarith
    obtain ⟨v, hv, hv'⟩ := hd t ht z hmax hr
    refine ⟨_, (hv.sub (hder t ht')).const_mul σ, ?_⟩
    rw [← heq]
    have hpos := mul_pos hε.1 (h.pos (cot_pos hr))
    rcases hs with rfl | rfl <;> linarith
  have hcmp := first_contact hcont hi hcontact b ⟨hab, le_rfl⟩ x
  change σ * d b x ≤ σ * radius F (τ ε b)
  unfold g at hcmp
  linarith


/-- Radial time inequality at a farthest point. -/
def Outer (F : ℝ → ℝ) (d : ℝ → X → ℝ) (t : ℝ) : Prop :=
  ∀ x, (∀ y, d t y ≤ d t x) → d t x ∈ Ioo (0 : ℝ) (π / 2) →
    ∃ v, HasDerivAt (fun s => d s x) v t ∧ v ≤ -F (cot (d t x))

/-- Radial time inequality at a nearest point. -/
def Inner (F : ℝ → ℝ) (d : ℝ → X → ℝ) (t : ℝ) : Prop :=
  ∀ x, (∀ y, d t x ≤ d t y) → d t x ∈ Ioo (0 : ℝ) (π / 2) →
    ∃ v, HasDerivAt (fun s => d s x) v t ∧ -F (cot (d t x)) ≤ v

variable {d : ℝ → X → ℝ}

theorem Speed.outer_compare (h : Speed F) (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ))
    (hu : u ∈ times F) (hb : u + (b - a) < 0)
    (h0 : ∀ x, d a x ≤ radius F u)
    (hd : ∀ t ∈ Ioc a b, Outer F d t) :
    ∀ x, d b x ≤ radius F (u + (b - a)) := by
  simpa only [one_mul] using signed_compare h hab hc hu hb (Or.inl (rfl : (1:ℝ) = 1))
    (by simpa only [one_mul] using h0)
    (by simpa only [one_mul, Outer] using hd)

theorem Speed.inner_compare (h : Speed F) (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ))
    (hu : u ∈ times F) (hb : u + (b - a) < 0)
    (h0 : ∀ x, radius F u ≤ d a x)
    (hd : ∀ t ∈ Ioc a b, Inner F d t) :
    ∀ x, radius F (u + (b - a)) ≤ d b x := by
  simpa only [neg_one_mul, neg_le_neg_iff] using signed_compare h hab hc hu hb
    (Or.inr (rfl : (-1:ℝ) = -1)) (by simpa only [neg_one_mul, neg_le_neg_iff] using h0)
    (by simpa only [neg_one_mul, neg_le_neg_iff, Inner] using hd)

/-- Once a solution is a round sphere it stays round, by comparison from both sides. -/
theorem Speed.round_unique (h : Speed F) (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ))
    (hu : u ∈ times F) (hb : u + (b - a) < 0)
    (h0 : ∀ x, d a x = radius F u)
    (hout : ∀ t ∈ Ioc a b, Outer F d t)
    (hin : ∀ t ∈ Ioc a b, Inner F d t) :
    ∀ x, d b x = radius F (u + (b - a)) :=
  fun x => le_antisymm (h.outer_compare hab hc hu hb (fun y => (h0 y).le) hout x)
    (h.inner_compare hab hc hu hb (fun y => (h0 y).ge) hin x)


/-- The flow cannot exist past the collapse of any enclosing spherical barrier. -/
theorem Speed.time_lt_collapse (h : Speed F)
    (hc : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ univ))
    (hu : u ∈ times F) (h0 : ∀ x, d a x ≤ radius F u)
    (hout : ∀ t ∈ Ioc a b, Outer F d t)
    (hne : ∀ t ∈ Ioc a b, ∃ x, 0 < d t x) : u + (b - a) < 0 := by
  by_contra! hbad
  have ha : a < a - u := by linarith [hu.1]
  have hb : a - u ≤ b := by linarith
  obtain ⟨x, hx⟩ := hne (a - u) ⟨ha, hb⟩
  have hc' : ContinuousOn (fun v => d v x) (Icc a b) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hv => ⟨hv, mem_univ x⟩)
  have hlim : Tendsto (fun v => d v x) (𝓝[<] (a - u)) (𝓝 (d (a - u) x)) :=
    (hc' _ ⟨ha.le, hb⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT ha) (fun _ hv => ⟨hv.1.le, hv.2.le.trans hb⟩))
  have hs : Tendsto (fun v => u + (v - a)) (𝓝[<] (a - u)) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun v => u + (v - a)) := by fun_prop
      have he : u + (a - u - a) = 0 := by ring
      rw [← he]
      exact hcont.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with v hv
      change v < a - u at hv
      change u + (v - a) < 0
      linarith
  apply hx.not_ge
  apply le_of_tendsto_of_tendsto hlim (h.collapse.comp hs)
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have htb := ht.2.le.trans hb
  exact h.outer_compare ht.1.le (hc.mono (prod_mono (Icc_subset_Icc_right htb) (Subset.refl _)))
    hu (by linarith [ht.2]) h0 (fun s hs' => hout s ⟨hs'.1, hs'.2.trans htb⟩) x

/-- At each time before zero, enclosure by a strictly convex geodesic sphere
forces the remaining lifetime to be no larger than that of the sphere. -/
theorem Speed.lifetime_le (h : Speed F)
    (hc : ContinuousOn (Function.uncurry d) (Ico a 0 ×ˢ univ))
    (hu : u ∈ times F) (h0 : ∀ x, d a x ≤ radius F u)
    (hout : ∀ t ∈ Ioo a 0, Outer F d t)
    (hne : ∀ t ∈ Ioo a 0, ∃ x, 0 < d t x) : u ≤ a := by
  by_contra! hbad
  have hb : a - u < 0 := by linarith
  have hsub : Icc a (a - u) ⊆ Ico a 0 := fun _ h' => ⟨h'.1, h'.2.trans_lt hb⟩
  have he := h.time_lt_collapse (hc.mono (prod_mono hsub (Subset.refl _))) hu h0
    (fun s hs => hout s ⟨hs.1, hs.2.trans_lt hb⟩)
    (fun s hs => hne s ⟨hs.1, hs.2.trans_lt hb⟩)
  linarith

/-- Lemma 3.2 at each slice. Compact containment in the open hemisphere
supplies a strictly convex round barrier. -/
theorem Speed.mem_times [Nonempty X] (h : Speed F) (ha : a < 0)
    (hc : ContinuousOn (Function.uncurry d) (Ico a 0 ×ˢ univ))
    (hopen : ∀ x, d a x < π / 2)
    (hout : ∀ t ∈ Ioo a 0, Outer F d t)
    (hne : ∀ t ∈ Ioo a 0, ∃ x, 0 < d t x) : a ∈ times F := by
  have hc' : ContinuousOn (d a) univ :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨⟨le_rfl, ha⟩, hx⟩)
  obtain ⟨x, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc'
  obtain ⟨r, hr, hπ⟩ := exists_between (max_lt (hopen x) (show (0:ℝ) < π / 2 by positivity))
  have hir : r ∈ Ioo (0 : ℝ) (π / 2) := ⟨(le_max_right _ _).trans_lt hr, hπ⟩
  have h0 : ∀ y, d a y ≤ radius F (-clock F r) := by
    intro y
    rw [h.radius_clock hir]
    exact (hmax (mem_univ y)).trans ((le_max_left _ _).trans hr.le)
  exact times_mono (h.clock_mem hir) (h.lifetime_le hc (h.clock_mem hir) h0 hout hne) ha


/-- The diagonal principal curvature as the radius varies. -/
theorem cot_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (π / 2)) :
    HasDerivAt Real.cot (-(1 + cot r ^ 2)) r := by
  have hs := (sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, pi_pos])).ne'
  rw [show Real.cot = fun z => Real.cos z / Real.sin z from funext Real.cot_eq_cos_div_sin]
  convert (Real.hasDerivAt_cos r).div (Real.hasDerivAt_sin r) hs using 1
  field_simp
  ring

private theorem times_convex (F : ℝ → ℝ) : Convex ℝ (times F) := by
  apply Set.OrdConnected.convex
  exact ⟨fun _ ha _ hb _ hx => times_mono ha hx.1 (hx.2.trans_lt hb.1)⟩

private theorem mono_of_hasDeriv {s : Set ℝ} (hs : Convex ℝ s) {g : ℝ → ℝ}
    (hd : ∀ t ∈ s, ∃ v, HasDerivAt g v t ∧ 0 ≤ v) : MonotoneOn g s := by
  have hdiff : DifferentiableOn ℝ g s := fun t ht =>
    (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg hs hdiff.continuousOn (hdiff.mono interior_subset)
  intro x hx
  obtain ⟨_, he, hle⟩ := hd x (interior_subset hx)
  rwa [he.deriv]

variable {c p : ℝ}

/-- Equation (2.2) on a round slice. The diffusion term vanishes. The two
reaction terms are the speed times its diagonal derivative, multiplied by
the squared principal curvature and by one, respectively. -/
theorem Speed.power_evolution (h : Speed F) (hc : 0 < c)
    (hf : ∀ k : ℝ, 0 < k → F k = (c * k) ^ p) {t : ℝ} (ht : t ∈ times F) :
    let k := fun u => cot (radius F u)
    let f := fun u => c * k u
    let D := p * f t ^ (p-1) * c
    HasDerivAt (fun u => f u ^ p) (f t ^ p * D * (k t ^ 2) + f t ^ p * D) t := by
  intro k f D
  have hr := (h.radius_spec ht).1
  have hpos : 0 < f t := mul_pos hc (cot_pos hr)
  have he := ((cot_deriv hr).comp t (h.radius_deriv ht)).const_mul c
  rw [hf _ (cot_pos hr)] at he
  have hs := he.rpow_const (p := p) (Or.inl hpos.ne')
  convert hs using 1
  · rfl
  · simp only [D,f,k,Function.comp_apply]
    ring

/-- The differential identity in Lemma 3.1(i). The normalization used in
the paper gives `c = n`. -/
theorem Speed.curvature_deriv (h : Speed F) (hc : 0 < c) (hp₀ : 0 < p)
    (hf : ∀ k : ℝ, 0 < k → F k = (c * k) ^ p) {t : ℝ} (ht : t ∈ times F) :
    let f := fun u => c * cot (radius F u)
    HasDerivAt f ((1 / c) * f t ^ (p + 2) + c * f t ^ p) t := by
  intro f
  have hr := (h.radius_spec ht).1
  have hpos : 0 < f t := mul_pos hc (cot_pos hr)
  have hd : DifferentiableAt ℝ f t :=
    (((cot_deriv hr).comp t (h.radius_deriv ht)).const_mul c).differentiableAt
  have hpow := hd.hasDerivAt.rpow_const (p := p) (Or.inl hpos.ne')
  have he := hpow.unique (h.power_evolution hc hf ht)
  have hq : 0 < f t ^ (p - 1) := Real.rpow_pos_of_pos hpos _
  have hid : deriv f t = 1 / c * f t ^ (p + 2) + c * f t ^ p := by
    have hid' : 1 / c * f t ^ (p + 2) + c * f t ^ p =
        c * (1 + cot (radius F t) ^ 2) * f t ^ p := by
      rw [Real.rpow_add hpos, Real.rpow_two]
      unfold f
      field_simp
      ring
    rw [hid']
    apply mul_right_cancel₀ hq.ne'
    apply mul_right_cancel₀ hp₀.ne'
    unfold f at he ⊢
    linear_combination he
  rw [← hid]
  exact hd.hasDerivAt

/-- Integrated estimate of Lemma 3.1(i), with arbitrary initial and final times. -/
theorem Speed.integrated_power (h : Speed F) (hc : 0 < c) (hp₀ : 0 < p) (hp : p < 1)
    (hf : ∀ k : ℝ, 0 < k → F k = (c * k) ^ p)
    (ha : a ∈ times F) (hb : b ∈ times F) (hab : a ≤ b) :
    let f := fun u => c * cot (radius F u)
    0 ≤ f a ^ (1 - p) ∧ f a ^ (1 - p) ≤ f b ^ (1 - p) - c * (1 - p) * (b - a) := by
  intro f
  have hpos : ∀ t ∈ times F, 0 < f t := fun t ht => mul_pos hc (cot_pos (h.radius_spec ht).1)
  have hm : MonotoneOn (fun t => f t ^ (1 - p) - c * (1 - p) * t) (times F) := by
    apply mono_of_hasDeriv (times_convex F)
    intro t ht
    have H := hpos t ht
    have hd := (h.curvature_deriv hc hp₀ hf ht).rpow_const (p := 1 - p) (Or.inl H.ne')
    refine ⟨_, hd.sub ((hasDerivAt_id' t).const_mul (c * (1 - p))), ?_⟩
    change 0 ≤ (1 / c * f t ^ (p + 2) + c * f t ^ p) * (1 - p) *
      f t ^ (1 - p - 1) - c * (1 - p) * 1
    rw [show 1 - p - 1 = -p by ring, Real.rpow_neg H.le]
    have Hp := Real.rpow_pos_of_pos H p
    have Hq := Real.rpow_pos_of_pos H (p + 2)
    have h1 := sub_pos.mpr hp
    field_simp
    nlinarith [mul_pos Hq h1]
  exact ⟨(Real.rpow_pos_of_pos (hpos a ha) _).le, by linarith [hm ha hb hab]⟩

/-- Lemma 3.1(i). The strictly convex solution has a finite backward
endpoint. Its two limits are the point and the equator. -/
theorem Speed.sublinear_power (h : Speed F) (hc : 0 < c) (hp₀ : 0 < p) (hp : p < 1)
    (hf : ∀ k : ℝ, 0 < k → F k = (c * k) ^ p) :
    ∃ T : ℝ, 0 < T ∧ times F = Ioo (-T) 0 ∧
      Tendsto (radius F) (𝓝[<] 0) (𝓝 0) ∧ Tendsto (radius F) (𝓝[>] (-T)) (𝓝 (π / 2)) := by
  obtain ⟨r, hr⟩ := nonempty_Ioo.mpr (show (0:ℝ) < π / 2 by positivity)
  have hb := h.clock_mem hr
  let b := -clock F r
  let C := (c * cot (radius F b)) ^ (1 - p)
  have hpos : 0 < c * (1 - p) := mul_pos hc (sub_pos.mpr hp)
  have hC : 0 < C := Real.rpow_pos_of_pos (mul_pos hc (cot_pos (h.radius_spec hb).1)) _
  have hbd : BddAbove (clock F '' Ioo (0 : ℝ) (π / 2)) := by
    refine ⟨C / (c * (1 - p)) - b, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total (-clock F s) b with hsb | hsb
    · obtain ⟨ha, he⟩ := h.integrated_power hc hp₀ hp hf (h.clock_mem hs) hb hsb
      rw [le_sub_iff_add_le, le_div_iff₀ hpos]
      change _ ≤ C - c * (1 - p) * (b - -clock F s) at he
      linarith
    · linarith [div_pos hC hpos]
  obtain ⟨T, ht, he⟩ := h.finite_iff.mpr hbd
  exact ⟨T, ht, he, h.collapse, h.equator he⟩


/-- The equation ṙ = -n cot r in Lemma 3.1(ii) has c = n. -/
theorem Speed.linear_radius (h : Speed F) (hf : ∀ k : ℝ, 0 < k → F k = c * k)
    {t : ℝ} (ht : t ∈ times F) : HasDerivAt (radius F) (-(c * cot (radius F t))) t := by
  rw [← hf _ (cot_pos (h.radius_spec ht).1)]
  exact h.radius_deriv ht

/-- Integration of the radial equation for a one-homogeneous speed. -/
theorem Speed.cos_radius (h : Speed F) (hf : ∀ k : ℝ, 0 < k → F k = c * k)
    {t : ℝ} (ht : t ∈ times F) : cos (radius F t) = exp (c * t) := by
  let g := fun u => log (cos (radius F u)) - c * u
  have hc : ∀ u ∈ times F, 0 < cos (radius F u) := by
    intro u hu
    have hr := (h.radius_spec hu).1
    exact cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], hr.2⟩
  have hd : ∀ u ∈ times F, HasDerivAt g 0 u := by
    intro u hu
    have hr := (h.radius_spec hu).1
    have hs := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, pi_pos])
    have he := ((h.linear_radius hf hu).cos.log (hc u hu).ne').sub
      ((hasDerivAt_id' u).const_mul c)
    rw [cot_eq_cos_div_sin] at he
    convert he using 1
    have hp := hc u hu
    field_simp
    ring
  have hm : MonotoneOn g (times F) := mono_of_hasDeriv (times_convex F)
    (fun s hs => ⟨0, hd s hs, le_rfl⟩)
  have hn : MonotoneOn (fun s => -g s) (times F) := mono_of_hasDeriv (times_convex F)
    (fun s hs => ⟨-0, (hd s hs).neg, by simp⟩)
  have hlim : Tendsto g (𝓝[<] 0) (𝓝 0) := by
    have he := ((Real.continuous_cos.continuousAt.tendsto.comp h.collapse).log (by simp)).sub
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ)) (a := 0))).const_mul c)
    simpa [g, Function.comp_def] using he
  have heq : ∀ᶠ u in 𝓝[<] (0 : ℝ), g t = g u := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
    have htu := times_mono ht hu.1.le hu.2
    exact le_antisymm (hm ht htu hu.1.le) (neg_le_neg_iff.mp (hn ht htu hu.1.le))
  have hg : log (cos (radius F t)) - c * t = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' heq) hlim
  rw [← sub_eq_zero.mp hg, exp_log (hc t ht)]

/-- Lemma 3.1(ii). A one-homogeneous speed gives an ancient round solution. -/
theorem Speed.one_homogeneous (h : Speed F) (hf : ∀ k : ℝ, 0 < k → F k = c * k) :
    times F = Iio 0 := by
  have hu : ¬BddAbove (clock F '' Ioo (0 : ℝ) (π / 2)) := by
    intro hb
    obtain ⟨T, hT, he⟩ := h.finite_iff.mpr hb
    have hlim : Tendsto (fun u => cos (radius F u)) (𝓝[>] (-T)) (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp (h.equator he)
    have hlim' : Tendsto (fun u => exp (c * u)) (𝓝[>] (-T)) (𝓝 (exp (c * -T))) :=
      (show Continuous (fun u => exp (c * u)) by fun_prop).continuousWithinAt
    have hsame : ∀ᶠ u in 𝓝[>] (-T), cos (radius F u) = exp (c * u) := by
      filter_upwards [Ioo_mem_nhdsGT (neg_neg_of_pos hT)] with u hu
      exact h.cos_radius hf (by rwa [he])
    exact (exp_pos (c * -T)).ne (tendsto_nhds_unique (hlim.congr' hsame) hlim')
  ext t
  refine ⟨fun ht => ht.1, fun ht => ⟨ht, ?_⟩⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, hrt⟩ := not_bddAbove_iff.mp hu (-t)
  exact ⟨r, hr, hrt⟩

