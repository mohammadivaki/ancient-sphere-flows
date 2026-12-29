module

public import Mathlib

/-!
# Geodesic spheres and their maximal time interval

On the diagonal of the positive cone the speed is a positive nondecreasing function
of one variable. The time remaining before collapse is the integral of the reciprocal
speed with respect to the radius. Its inverse gives the shrinking sphere including
the case of a speed singular at the equator.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace AncientSphere.Round

/-- Assumption 1.1 restricted to the diagonal. -/
structure Speed (F : ℝ → ℝ) : Prop where
  zero : F 0 = 0
  pos : ∀ {k}, 0 < k → 0 < F k
  mono : MonotoneOn F (Ioi 0)
  cont : ContinuousOn F (Ioi 0)

/-- The time until a round sphere of radius `r` collapses. -/
def clock (F : ℝ → ℝ) (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, (F (cot u))⁻¹

/-- The maximal time interval, expressed without a finiteness assumption. -/
def times (F : ℝ → ℝ) : Set ℝ :=
  {t | t < 0 ∧ ∃ r ∈ Ioo (0 : ℝ) (π / 2), -t < clock F r}

def radius (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  Function.invFunOn (clock F) (Ioo 0 (π / 2)) (-t)

variable {F : ℝ → ℝ} {a b t r : ℝ}

theorem cot_pos (hr : r ∈ Ioo (0 : ℝ) (π / 2)) : 0 < cot r := by
  rw [cot_eq_cos_div_sin]
  exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hr.1], hr.2⟩)
    (sin_pos_of_pos_of_lt_pi hr.1 (by linarith [Real.pi_pos, hr.2]))

theorem cot_anti : AntitoneOn Real.cot (Ioo 0 (π / 2)) := by
  intro x hx y hy hxy
  have hp := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  have he := Real.strictMonoOn_tan.monotoneOn
    (show x ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩)
    (show y ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩) hxy
  simpa only [Real.tan_eq_sin_div_cos, inv_div, Real.cot_eq_cos_div_sin] using inv_anti₀ hp he

theorem Speed.inv_integrable (h : Speed F) (hr : r ∈ Ioo (0 : ℝ) (π / 2)) :
    IntervalIntegrable (fun u => (F (cot u))⁻¹) volume 0 r := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le hr.1.le]
  intro x hx y hy hxy
  rcases hy.1.eq_or_lt with h0 | h0
  · rw [show x = y by linarith [Real.pi_pos, hx.1]]
  have hpy : y ∈ Ioo (0 : ℝ) (π / 2) := ⟨h0, hy.2.trans_lt hr.2⟩
  rcases hx.1.eq_or_lt with h1 | h1
  · subst x
    simp only [show Real.cot 0 = 0 by simp [cot_eq_cos_div_sin], h.zero, inv_zero]
    exact (inv_pos.mpr (h.pos (cot_pos hpy))).le
  have hpx : x ∈ Ioo (0 : ℝ) (π / 2) := ⟨h1, hx.2.trans_lt hr.2⟩
  exact inv_anti₀ (h.pos (cot_pos hpy))
    (h.mono (cot_pos hpy) (cot_pos hpx) (cot_anti hpx hpy hxy))

theorem Speed.clock_deriv (h : Speed F) (hr : r ∈ Ioo (0 : ℝ) (π / 2)) :
    HasDerivAt (clock F) (F (cot r))⁻¹ r := by
  have hc : ContinuousOn (fun u => (F (cot u))⁻¹) (Ioo (0 : ℝ) (π / 2)) := by
    refine continuousOn_of_forall_continuousAt ?_
    intro u hu
    refine ContinuousAt.inv₀ (f := fun z => F (cot z)) (a := u) ?_ (h.pos (cot_pos hu)).ne'
    refine (h.cont.continuousAt (Ioi_mem_nhds (cot_pos hu))).comp (f := cot) (x := u) ?_
    rw [show Real.cot = fun z => Real.cos z / Real.sin z from funext Real.cot_eq_cos_div_sin]
    exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt
      (sin_pos_of_pos_of_lt_pi hu.1 (by linarith [Real.pi_pos, hu.2])).ne'
  exact intervalIntegral.integral_hasDerivAt_right (h.inv_integrable hr)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt (isOpen_Ioo.mem_nhds hr))

@[simp] theorem clock_zero (F : ℝ → ℝ) : clock F 0 = 0 := by simp [clock]

theorem Speed.clock_cont (h : Speed F) (hr : r ∈ Ioo (0 : ℝ) (π / 2)) :
    ContinuousOn (clock F) (Icc 0 r) := by
  rw [← uIcc_of_le hr.1.le]
  exact intervalIntegral.continuousOn_primitive_interval' (h.inv_integrable hr) left_mem_uIcc

theorem Speed.clock_strictMono (h : Speed F) :
    StrictMonoOn (clock F) (Ico 0 (π / 2)) := by
  intro x hx y hy hxy
  have hy' : y ∈ Ioo (0 : ℝ) (π / 2) := ⟨hx.1.trans_lt hxy, hy.2⟩
  have hm : StrictMonoOn (clock F) (Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.clock_cont hy')
    rw [interior_Icc]
    intro u hu
    have hu' : u ∈ Ioo (0 : ℝ) (π / 2) := ⟨hu.1, hu.2.trans hy.2⟩
    rw [(h.clock_deriv hu').deriv]
    exact inv_pos.mpr (h.pos (cot_pos hu'))
  exact hm ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy

theorem Speed.clock_pos (h : Speed F) (hr : r ∈ Ioo (0 : ℝ) (π / 2)) :
    0 < clock F r := by
  simpa using h.clock_strictMono ⟨le_rfl, hr.1.trans hr.2⟩ ⟨hr.1.le, hr.2⟩ hr.1

theorem Speed.clock_mem (h : Speed F) (hr : r ∈ Ioo (0 : ℝ) (π / 2)) :
    -clock F r ∈ times F := by
  obtain ⟨s, hrs, hs⟩ := exists_between hr.2
  refine ⟨neg_neg_of_pos (h.clock_pos hr), s, ⟨hr.1.trans hrs, hs⟩, ?_⟩
  rw [neg_neg]
  exact h.clock_strictMono ⟨hr.1.le, hr.2⟩ ⟨(hr.1.trans hrs).le, hs⟩ hrs

theorem times_open (F : ℝ → ℝ) : IsOpen (times F) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨ht, r, hr, hrt⟩
  refine mem_of_superset (Ioo_mem_nhds (neg_lt.mp hrt) ht) ?_
  exact fun s hs => ⟨hs.2, r, hr, neg_lt.mpr hs.1⟩

theorem times_mono (ha : a ∈ times F) (hab : a ≤ b) (hb : b < 0) : b ∈ times F := by
  obtain ⟨r, hr, hrt⟩ := ha.2
  exact ⟨hb, r, hr, (neg_le_neg hab).trans_lt hrt⟩

theorem Speed.radius_spec (h : Speed F) (ht : t ∈ times F) :
    radius F t ∈ Ioo (0 : ℝ) (π / 2) ∧ clock F (radius F t) = -t := by
  apply Function.invFunOn_pos
  obtain ⟨ht, r, hr, hrt⟩ := ht
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hr.1.le (h.clock_cont hr)
    (show -t ∈ Icc (clock F 0) (clock F r) by
      exact ⟨by rw [clock_zero]; linarith, hrt.le⟩)
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.trans_lt hr.2⟩, hxe⟩
  rintro rfl
  rw [clock_zero] at hxe
  linarith

theorem Speed.radius_clock (h : Speed F) (hr : r ∈ Ioo (0 : ℝ) (π / 2)) :
    radius F (-clock F r) = r := by
  obtain ⟨hu, he⟩ := h.radius_spec (h.clock_mem hr)
  exact h.clock_strictMono.injOn ⟨hu.1.le, hu.2⟩ ⟨hr.1.le, hr.2⟩ (he.trans (neg_neg _))

theorem Speed.radius_anti (h : Speed F) : StrictAntiOn (radius F) (times F) := by
  intro a ha b hb hab
  obtain ⟨ha', ea⟩ := h.radius_spec ha
  obtain ⟨hb', eb⟩ := h.radius_spec hb
  by_contra! hle
  have := h.clock_strictMono.monotoneOn ⟨ha'.1.le, ha'.2⟩ ⟨hb'.1.le, hb'.2⟩ hle
  linarith

theorem Speed.radius_cont (h : Speed F) (ht : t ∈ times F) :
    ContinuousAt (radius F) t := by
  have hmono : StrictMonoOn (fun s => -radius F s) (times F) :=
    fun _ ha _ hb hab => neg_lt_neg (h.radius_anti ha hb hab)
  have he : (fun s => -radius F s) '' times F ∈ 𝓝 (-radius F t) := by
    obtain ⟨⟨hc, hd⟩, _⟩ := h.radius_spec ht
    refine mem_of_superset (Ioo_mem_nhds (neg_lt_neg hd) (neg_lt_neg hc)) ?_
    intro u hu
    have hn : -u ∈ Ioo (0 : ℝ) (π / 2) := by constructor <;> linarith [hu.1, hu.2]
    exact ⟨_, h.clock_mem hn, by simp only [h.radius_clock hn, neg_neg]⟩
  simpa using (hmono.continuousAt_of_image_mem_nhds ((times_open F).mem_nhds ht) he).neg

/-- The radial equation of the geodesic sphere. -/
theorem Speed.radius_deriv (h : Speed F) (ht : t ∈ times F) :
    HasDerivAt (radius F) (-F (cot (radius F t))) t := by
  have hr := (h.radius_spec ht).1
  have he : ∀ᶠ u in 𝓝 t, -clock F (radius F u) = u := by
    filter_upwards [(times_open F).mem_nhds ht] with u hu
    rw [(h.radius_spec hu).2, neg_neg]
  simpa using HasDerivAt.of_local_left_inverse (h.radius_cont ht)
    (h.clock_deriv hr).neg (neg_ne_zero.mpr (inv_ne_zero (h.pos (cot_pos hr)).ne')) he


/-- Collapse of the maximal spherical solution. -/
theorem Speed.collapse (h : Speed F) :
    Tendsto (radius F) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  have hp : (0 : ℝ) < π / 2 := by positivity
  obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hp
  have hmem : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ times F := by
    filter_upwards [Ioo_mem_nhdsLT (h.clock_mem hr).1] with t ht
    exact times_mono (h.clock_mem hr) ht.1.le ht.2
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [hmem] with t ht
    exact hl.trans (h.radius_spec ht).1.1
  · intro u hu
    obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hu hp)
    have hvr : v ∈ Ioo (0 : ℝ) (π / 2) := ⟨hv, hv'.trans_le (min_le_right _ _)⟩
    filter_upwards [Ioo_mem_nhdsLT (h.clock_mem hvr).1] with t ht
    have H := h.radius_anti (h.clock_mem hvr) (times_mono (h.clock_mem hvr) ht.1.le ht.2) ht.1
    rw [h.radius_clock hvr] at H
    exact H.trans (hv'.trans_le (min_le_left _ _))

/-- The maximal interval is finite exactly when the time integral is bounded. -/
theorem Speed.finite_iff (h : Speed F) :
    (∃ T : ℝ, 0 < T ∧ times F = Ioo (-T) 0) ↔
      BddAbove (clock F '' Ioo (0 : ℝ) (π / 2)) := by
  constructor
  · rintro ⟨T, _, e⟩
    refine ⟨T, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have ht := h.clock_mem hr
    rw [e] at ht
    exact (neg_lt_neg_iff.mp ht.1).le
  · intro hb
    let A := clock F '' Ioo (0 : ℝ) (π / 2)
    obtain ⟨u, hu⟩ := nonempty_Ioo.mpr (show (0 : ℝ) < π / 2 by positivity)
    have hne : A.Nonempty := ⟨_, u, hu, rfl⟩
    refine ⟨sSup A, (h.clock_pos hu).trans_le (le_csSup hb ⟨u, hu, rfl⟩), ?_⟩
    ext t
    constructor
    · rintro ⟨ht, r, hr, hrt⟩
      exact ⟨neg_lt.mp (hrt.trans_le (le_csSup hb ⟨r, hr, rfl⟩)), ht⟩
    · rintro ⟨ht, h0⟩
      obtain ⟨_, ⟨r, hr, rfl⟩, hrt⟩ := exists_lt_of_lt_csSup hne (neg_lt.mpr ht)
      exact ⟨h0, r, hr, hrt⟩

/-- At the finite backward endpoint the radii approach the equator. -/
theorem Speed.equator (h : Speed F) {T : ℝ} (e : times F = Ioo (-T) 0) :
    Tendsto (radius F) (𝓝[>] (-T)) (𝓝 (π / 2)) := by
  have aux : ∀ u < π / 2, ∀ᶠ t in 𝓝[>] (-T), u < radius F t ∧ radius F t < π / 2 := by
    intro u hu
    obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hu (show (0 : ℝ) < π / 2 by positivity))
    have hir : r ∈ Ioo (0 : ℝ) (π / 2) := ⟨(le_max_right _ _).trans_lt hr, hr'⟩
    have he := h.clock_mem hir
    rw [e] at he
    filter_upwards [Ioo_mem_nhdsGT he.1] with t ht
    have hmt : t ∈ times F := e.symm ▸ (show t ∈ Ioo (-T) 0 from ⟨ht.1, ht.2.trans he.2⟩)
    have hm := h.radius_anti hmt (h.clock_mem hir) ht.2
    rw [h.radius_clock hir] at hm
    exact ⟨((le_max_left _ _).trans_lt hr).trans hm, (h.radius_spec hmt).1.2⟩
  apply tendsto_order.mpr
  exact ⟨fun u hu => (aux u hu).mono fun _ ht => ht.1, fun u hu =>
    (aux 0 (by positivity)).mono fun _ ht => ht.2.trans hu⟩

end AncientSphere.Round

