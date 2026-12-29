module

public import AncientSphere.Limit
public import AncientSphere.Lifespan

/-!
# Outer spherical barriers for the evolving hypersurface

At a point farthest from the pole, the first variation identifies the meridian
direction with the normal, and the second variation in each principal direction
compares its curvature with the curvature of the enclosing sphere. The resulting
time derivative inequality gives the avoidance argument of Lemma 3.2 and §5.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere

/-- At a local minimum the second variation is nonnegative. -/
theorem second_variation_nonneg {f g : ℝ → ℝ} {a : ℝ} (h : IsLocalMin f 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t)
    (hdd : HasDerivAt g a 0) : 0 ≤ a := by
  by_contra! ha
  have hz := h.hasDerivAt_eq_zero hd.self_of_nhds
  have hsl := (hdd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (gt_mem_nhds ha)
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), (f 0 ≤ f s ∧ HasDerivAt f (g s) s ∧ g s < 0) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,
      hd.filter_mono nhdsWithin_le_nhds, hsl, self_mem_nhdsWithin] with s hfs hds hs hs0
    refine ⟨hfs, hds, ?_⟩
    change slope g 0 s < 0 at hs
    rw [slope_def_field, hz, sub_zero, sub_zero, div_lt_iff₀ (show 0 < s from hs0)] at hs
    simpa using hs
  obtain ⟨r, hr, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨s, hs, hsr⟩ := exists_between (show 0 < r from hr)
  have hd' : ∀ x ∈ Icc 0 s, HasDerivAt f (g x) x := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · exact hd.self_of_nhds
    · exact (hI ⟨hx0, hx.2.trans_lt hsr⟩).2.1
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope f g hs
    (fun z hz => (hd' z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd' z ⟨hz.1.le, hz.2.le⟩)
  have hneg := (hI ⟨hx.1, hx.2.trans hsr⟩).2.2
  rw [heq] at hneg
  exact hneg.not_ge (div_nonneg (sub_nonneg.mpr (hI ⟨hs, hsr⟩).1) (sub_nonneg.mpr hs.le))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

def diag (F : (Fin n → ℝ) → ℝ) (u : ℝ) : ℝ := F (fun _ => u)

def distanceTo (P : ℝ → X → E) (e : E) (t : ℝ) (x : X) : ℝ := arccos ⟪P t x,e⟫

/-- The spatial curves are local. For the second variation one may take
unit speed geodesics on the time slice in its principal directions. -/
structure OuterGeometry (F : (Fin n → ℝ) → ℝ) (M : ℝ → Set (E × E))
    (P N : ℝ → X → E) (k : ℝ → X → Fin n → ℝ)
    (J : Set ℝ := Round.times (diag F)) : Prop where
  speed : Round.Speed (diag F)
  mono : MonotoneOn F (Ici 0)
  cont : ContinuousOn (Function.uncurry P) (J ×ˢ univ)
  image : ∀ t ∈ J, M t = range (fun x => (P t x,N t x))
  point : ∀ t ∈ J, ∀ x, ‖P t x‖ = 1
  normal : ∀ t ∈ J, ∀ x, ‖N t x‖ = 1
  orth : ∀ t ∈ J, ∀ x, ⟪P t x,N t x⟫ = 0
  nonneg : ∀ t ∈ J, ∀ x i, 0 ≤ k t x i
  motion : ∀ t ∈ J, ∀ x,
    HasDerivAt (fun s => P s x) (F (k t x) • N t x) t
  tangent : ∀ t ∈ J, ∀ x, ∀ v : E,
    ⟪P t x,v⟫ = 0 → ⟪N t x,v⟫ = 0 →
    ∃ γ : ℝ → E, γ 0 = P t x ∧ (∀ᶠ s in 𝓝 (0:ℝ), γ s ∈ range (P t)) ∧
      HasDerivAt γ v 0
  principal : ∀ t ∈ J, ∀ x i,
    ∃ γ V : ℝ → E, γ 0 = P t x ∧ ‖V 0‖ = 1 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), γ s ∈ range (P t) ∧ HasDerivAt γ (V s) s) ∧
      HasDerivAt V (-P t x + k t x i • N t x) 0

namespace OuterGeometry

variable {F : (Fin n → ℝ) → ℝ} {M : ℝ → Set (E × E)}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ}
section General
variable {J : Set ℝ} (h : OuterGeometry F M P N k J)
variable {e : E} {t : ℝ} {x : X}

include h


theorem pythagoras (ht : t ∈ J) (he : ‖e‖ = 1)
    (hmin : ∀ y, ⟪P t x,e⟫ ≤ ⟪P t y,e⟫) :
    ⟪P t x,e⟫ ^ 2 + ⟪N t x,e⟫ ^ 2 = 1 := by
  let v := e - (⟪P t x,e⟫ • P t x + ⟪N t x,e⟫ • N t x)
  have hp : ⟪P t x,v⟫ = 0 := by
    simp [v, inner_sub_right, inner_add_right, real_inner_smul_right,
      h.point _ ht x, h.orth _ ht x]
  have hn : ⟪N t x,v⟫ = 0 := by
    have hnp : ⟪N t x,P t x⟫ = 0 := by rw [real_inner_comm, h.orth _ ht x]
    simp [v, inner_sub_right, inner_add_right, real_inner_smul_right,
      h.normal _ ht x, hnp]
  obtain ⟨γ,hγ,hs,hd⟩ := h.tangent _ ht x v hp hn
  have hloc : IsLocalMin (fun s => ⟪γ s,e⟫) 0 := by
    apply hs.mono
    rintro s ⟨y,hy⟩
    change ⟪γ 0,e⟫ ≤ ⟪γ s,e⟫
    rw [hγ,← hy]
    exact hmin y
  have hz := hloc.hasDerivAt_eq_zero (hd.inner ℝ (hasDerivAt_const _ e))
  simp only [inner_zero_right,zero_add,v,inner_sub_left,inner_add_left,
    real_inner_smul_left,inner_self_one he] at hz
  linarith

theorem principal_ineq (ht : t ∈ J)
    (hmin : ∀ y, ⟪P t x,e⟫ ≤ ⟪P t y,e⟫) (i : Fin n) :
    ⟪P t x,e⟫ ≤ k t x i * ⟪N t x,e⟫ := by
  obtain ⟨γ,V,hγ,_,hv,hd⟩ := h.principal _ ht x i
  have hloc : IsLocalMin (fun s => ⟪γ s,e⟫) 0 := by
    apply hv.mono
    rintro s ⟨⟨y,hy⟩,_⟩
    change ⟪γ 0,e⟫ ≤ ⟪γ s,e⟫
    rw [hγ,← hy]
    exact hmin y
  have hg : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun r => ⟪γ r,e⟫) ⟪V s,e⟫ s := by
    filter_upwards [hv] with s hs
    simpa using hs.2.inner ℝ (hasDerivAt_const s e)
  have hz := second_variation_nonneg (g := fun r => ⟪V r,e⟫) hloc hg
    (hd.inner ℝ (hasDerivAt_const _ e))
  simp only [inner_zero_right, zero_add, inner_add_left, inner_neg_left,
    real_inner_smul_left] at hz
  linarith

/-- A supporting hemisphere at a smooth boundary point has normal equal
to the inward unit normal there. -/
theorem normal_at_contact {D : Set E} (ht : t ∈ J) (bd : Body D (M t))
    (he : e ∈ polar D) (hz : ⟪P t x,e⟫ = 0) : e = N t x := by
  have hp (z : X) : (P t z,N t z) ∈ M t := by rw [h.image t ht]; exact ⟨z,rfl⟩
  have hmin : ∀ z, ⟪P t x,e⟫ ≤ ⟪P t z,e⟫ := fun z =>
    hz.le.trans (he.2 _ (bd.boundary _ (hp z)))
  have hs := h.pythagoras ht he.1 hmin
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_add] at hs
  rcases sq_eq_one_iff.mp hs with hpos | hneg
  · have hn := norm_sub_sq_real (N t x) e
    rw [h.normal _ ht,he.1,hpos] at hn
    symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith
  · have hn := norm_add_sq_real (N t x) e
    rw [h.normal _ ht,he.1,hneg] at hn
    have hz' : N t x + e = 0 := norm_eq_zero.mp (by nlinarith)
    obtain ⟨a,_,ε,hε,hi⟩ := bd.interior
    have hh := hi (N t x) (bd.supports _ (hp x))
    rw [eq_neg_of_add_eq_zero_left hz',inner_neg_right] at hh
    linarith [hi e he]

/-- Open-hemisphere conclusion used from [12] for a smooth convex slice
which is not an equator. -/
theorem open_hemisphere [Nonempty X] {D : Set E} (ht : t ∈ J) (bd : Body D (M t))
    (hne : ∀ v : E, ‖v‖ = 1 → D ≠ {z : E | 0 ≤ ⟪z,v⟫}) :
    ∃ a : E, ‖a‖ = 1 ∧ ∀ x, 0 < ⟪P t x,a⟫ := by
  obtain ⟨q,hq⟩ := bd.proper
  have hex : ∃ w ∈ polar D, w ≠ q := by
    by_contra! hbad
    apply hne q hq.1
    refine Subset.antisymm (fun z hz => hq.2 z hz) ?_
    intro z hz
    exact bd.closedHull _ (fun p hp => by rw [hbad _ (bd.supports _ hp)]; exact hz)
  obtain ⟨w,hw,hneq⟩ := hex
  have hpos : ∀ x, 0 < ⟪P t x,q + w⟫ := by
    intro x
    have hm : (P t x,N t x) ∈ M t := by rw [h.image _ ht]; exact ⟨x,rfl⟩
    have hP : P t x ∈ D := bd.boundary _ hm
    rw [inner_add_right]
    by_contra! hbad
    have hq' := hq.2 _ hP
    have hw' := hw.2 _ hP
    exact hneq ((h.normal_at_contact ht bd hw (x := x) (by linarith)).trans
      (h.normal_at_contact ht bd hq (x := x) (by linarith)).symm)
  obtain ⟨z⟩ := ‹Nonempty X›
  have hnorm : 0 < ‖q + w‖ := norm_pos_iff.mpr (by
    intro heq
    have := hpos z
    rw [heq,inner_zero_right] at this
    exact lt_irrefl _ this)
  refine ⟨‖q+w‖⁻¹ • (q+w), ?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm),inv_mul_cancel₀ hnorm.ne']
  intro x
  rw [real_inner_smul_right]
  exact mul_pos (inv_pos.mpr hnorm) (hpos x)

variable [NeZero n]

theorem outer (ht : t ∈ J) (he : ‖e‖ = 1) :
    Round.Outer (diag F) (distanceTo P e) t := by
  intro x hmax hd
  have hc : 0 < ⟪P t x,e⟫ := arccos_lt_pi_div_two.mp hd.2
  have hl : ⟪P t x,e⟫ < 1 := arccos_pos.mp hd.1
  have hmin : ∀ y, ⟪P t x,e⟫ ≤ ⟪P t y,e⟫ := by
    intro y
    by_contra! hbad
    have hlow : -1 ≤ ⟪P t y,e⟫ := by
      have := abs_real_inner_le_norm (P t y) e
      rw [h.point _ ht, he, mul_one] at this
      exact (abs_le.mp this).1
    exact (hmax y).not_gt (arccos_lt_arccos hlow hbad hl.le)
  have hineq := h.principal_ineq ht hmin
  have hn : 0 < ⟪N t x,e⟫ := by
    by_contra! hbad
    exact hc.not_ge ((hineq 0).trans (mul_nonpos_of_nonneg_of_nonpos (h.nonneg _ ht x 0) hbad))
  have hs : √(1 - ⟪P t x,e⟫ ^ 2) = ⟪N t x,e⟫ := by
    rw [show 1 - ⟪P t x,e⟫ ^ 2 = ⟪N t x,e⟫ ^ 2 by linarith [h.pythagoras ht he hmin],
      Real.sqrt_sq hn.le]
  have hcot : cot (distanceTo P e t x) = ⟪P t x,e⟫ / ⟪N t x,e⟫ := by
    rw [distanceTo, cot_eq_cos_div_sin, cos_arccos (by linarith) hl.le, sin_arccos, hs]
  have hd' := (Real.hasDerivAt_arccos (by linarith : ⟪P t x,e⟫ ≠ -1) hl.ne).comp t
    ((h.motion _ ht x).inner ℝ (hasDerivAt_const t e))
  simp only [inner_zero_right, zero_add, real_inner_smul_left, hs] at hd'
  refine ⟨-F (k t x), ?_, ?_⟩
  · convert hd' using 1
    all_goals first | rfl | field_simp
  · apply neg_le_neg
    refine h.mono (show (fun _ => cot (distanceTo P e t x) : Fin n → ℝ) ∈ Ici 0 from
      fun _ => (Round.cot_pos hd).le) (h.nonneg _ ht x) ?_
    intro i
    rw [hcot]
    exact (div_le_iff₀ hn).mpr (hineq i)


theorem spread [Nonempty X] (ht : t ∈ J) (he : ‖e‖ = 1) :
    ∃ x, 0 < distanceTo P e t x := by
  by_contra! hbad
  have heq : ∀ x, P t x = e := by
    intro x
    have hu := arccos_eq_zero.mp (le_antisymm (hbad x) (arccos_nonneg _))
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs := norm_sub_sq_real (P t x) e
    rw [h.point _ ht, he] at hs
    nlinarith
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨γ,V,_,hv,hγ,_⟩ := h.principal _ ht x 0
  have hevent : ∀ᶠ s in 𝓝 (0:ℝ), γ s = e := by
    filter_upwards [hγ] with s hs
    obtain ⟨y,hy⟩ := hs.1
    exact hy.symm.trans (heq y)
  have he' : HasDerivAt γ 0 0 := (hasDerivAt_const (0:ℝ) e).congr_of_eventuallyEq hevent
  rw [hγ.self_of_nhds.2.unique he', norm_zero] at hv
  exact zero_ne_one hv

variable [CompactSpace X] [Nonempty X]

theorem lifetime_on (hsub : Ico t 0 ⊆ J) (he : ‖e‖ = 1)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (π/2))
    (hbound : ∀ x, distanceTo P e t x ≤ r) : -Round.clock (diag F) r ≤ t := by
  have hc : ContinuousOn (Function.uncurry (distanceTo P e)) (Ico t 0 ×ˢ univ) := by
    have hp := h.cont.mono (prod_mono hsub (Subset.refl (univ : Set X)))
    exact Real.continuous_arccos.comp_continuousOn (hp.inner continuousOn_const)
  apply h.speed.lifetime_le hc (h.speed.clock_mem hr)
  · rw [h.speed.radius_clock hr]
    exact hbound
  · exact fun _ hs => h.outer (hsub ⟨hs.1.le, hs.2⟩) he
  · exact fun _ hs => h.spread (hsub ⟨hs.1.le, hs.2⟩) he

/-- Lemma 3.2. The time interval of a non-equatorial flow is contained
in the maximal interval of the shrinking spheres. -/
theorem lemma_3_2 {K : ℝ → Set E} (hJ : J ⊆ Iio 0)
    (hInt : ∀ t ∈ J, Ico t 0 ⊆ J)
    (bd : ∀ t ∈ J, Body (K t) (M t))
    (hne : ∀ t ∈ J, ∀ v : E, ‖v‖ = 1 → K t ≠ {z : E | 0 ≤ ⟪z,v⟫}) :
    J ⊆ Round.times (diag F) := by
  intro t ht
  obtain ⟨a,ha,hpos⟩ := h.open_hemisphere ht (bd t ht) (hne t ht)
  have hc : ContinuousOn (Function.uncurry (distanceTo P a)) (Ico t 0 ×ˢ univ) := by
    have hp := h.cont.mono (prod_mono (hInt t ht) (Subset.refl (univ : Set X)))
    exact Real.continuous_arccos.comp_continuousOn (hp.inner continuousOn_const)
  apply h.speed.mem_times (hJ ht) hc (fun x => arccos_lt_pi_div_two.mpr (hpos x))
  · exact fun _ hs => h.outer (hInt t ht ⟨hs.1.le, hs.2⟩) ha
  · exact fun _ hs => h.spread (hInt t ht ⟨hs.1.le, hs.2⟩) ha

/-- Finite endpoint formulation of Lemma 3.2. -/
theorem lemma_3_2_finite {K : ℝ → Set E} {T S : ℝ}
    (hJ : J = Ioo (-T) 0) (hS : 0 < S) (hT : Round.times (diag F) = Ioo (-S) 0)
    (bd : ∀ t ∈ J, Body (K t) (M t))
    (hne : ∀ t ∈ J, ∀ v : E, ‖v‖ = 1 → K t ≠ {z : E | 0 ≤ ⟪z,v⟫}) :
    T ≤ S := by
  subst J
  have hsub := h.lemma_3_2 Ioo_subset_Iio_self
    (fun t ht _ hs => ⟨ht.1.trans_le hs.1, hs.2⟩) bd hne
  rw [hT] at hsub
  by_contra! hbad
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hbad)
  have hmid := hsub (show -S - ε/2 ∈ Ioo (-T) 0 from ⟨by linarith, by linarith⟩)
  linarith [hmid.1]

end General

variable [NeZero n] [CompactSpace X] [Nonempty X] (h : OuterGeometry F M P N k)

include h

theorem lifetime {t : ℝ} (ht : t ∈ Round.times (diag F)) {e : E} (he : ‖e‖ = 1)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (π/2))
    (hbound : ∀ x, distanceTo P e t x ≤ r) : -Round.clock (diag F) r ≤ t :=
  h.lifetime_on (fun _ hs => Round.times_mono ht hs.1 hs.2) he hr hbound

/-- No open cap of radius below π/2 contains all sufficiently early slices of a
quasi-ancient flow. This is the barrier argument used in the rigidity step. -/
theorem noCap {t₀ : ℝ} (ht₀ : t₀ ∈ Round.times (diag F)) :
    ∀ a : E, ∀ b : ℝ, 0 < b → ∃ t ∈ Round.times (diag F), t ≤ t₀ ∧
      ∃ p ∈ M t, ⟪p.1,a⟫ < b := by
  intro a b hb
  by_cases ha : a = 0
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨t₀, ht₀, le_rfl, (P t₀ x, N t₀ x), ?_, by simpa [ha]⟩
    rw [h.image _ ht₀]
    exact ⟨x, rfl⟩
  let e := ‖a‖⁻¹ • a
  have hnorm := norm_pos_iff.mpr ha
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ hnorm.ne']
  let c := ‖a‖⁻¹ * b
  have hc : 0 < c := mul_pos (inv_pos.mpr hnorm) hb
  obtain ⟨r, hr, hπ⟩ := exists_between (arccos_lt_pi_div_two.mpr hc)
  have hir : r ∈ Ioo (0:ℝ) (π / 2) := ⟨(arccos_nonneg _).trans_lt hr,hπ⟩
  have hm : min t₀ (-Round.clock (diag F) r) ∈ Round.times (diag F) :=
    min_rec (fun _ => ht₀) (fun _ => h.speed.clock_mem hir)
  have hex : ∀ᶠ s in 𝓝[<] (min t₀ (-Round.clock (diag F) r)),
      s ∈ Round.times (diag F) ∧ s < min t₀ (-Round.clock (diag F) r) :=
    (((Round.times_open (diag F)).eventually_mem hm).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨s, hs, hlt⟩ := hex.exists
  refine ⟨s, hs, (hlt.trans_le (min_le_left _ _)).le, ?_⟩
  by_contra! hbad
  have hbound : ∀ x, distanceTo P e s x ≤ r := by
    intro x
    refine (arccos_le_arccos ?_).trans hr.le
    have hmem : (P s x,N s x) ∈ M s := by rw [h.image _ hs]; exact ⟨x, rfl⟩
    rw [show e = ‖a‖⁻¹ • a from rfl, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hbad _ hmem) (inv_nonneg.mpr hnorm.le)
  exact (hlt.trans_le (min_le_right _ _)).not_ge (h.lifetime hs he hir hbound)

end OuterGeometry
end AncientSphere

