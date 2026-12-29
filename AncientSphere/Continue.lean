module

public import AncientSphere.Limit

/-!
# Continuation of the centre of symmetry
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every supporting hemisphere has the pole in its interior. -/
def HasPole (M : Set (E × E)) (e : E) : Prop := ∀ p ∈ M, 0 < ⟪e,p.2⟫

/-- Cone of a closed geodesic ball about the unit vector e. The value 0
of the parameter corresponds to a hemisphere. -/
def IsCap (K : Set E) (e : E) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x : E, x ∈ K ↔ c * ‖x - ⟪x,e⟫ • e‖ ≤ ⟪x,e⟫

variable {e m : E} {K : Set E}

/-- A horizontal inward normal is impossible if the test point e − r m
lies in the body. -/
theorem cap_test_point (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hperp : ⟪e,m⟫ = 0)
    {r c : ℝ} (hr : 0 ≤ r) (hc : c * r ≤ 1)
    (hK : ∀ x : E, x ∈ K ↔ c * ‖x - ⟪x,e⟫ • e‖ ≤ ⟪x,e⟫) :
    e - r • m ∈ K := by
  apply (hK _).mpr
  rw [inner_sub_left, inner_self_one he, real_inner_smul_left, real_inner_comm e m,
    hperp, mul_zero, sub_zero, one_smul,
    show e - r • m - e = -(r • m) by abel,
    norm_neg, norm_smul, hm, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  exact hc

theorem IsCap.polar_pos (h : IsCap K e) (he : ‖e‖ = 1) (hm : m ∈ polar K) :
    0 < ⟪e,m⟫ := by
  obtain ⟨c,hc,hK⟩ := h
  have heK : e ∈ K := (hK _).mpr (by simp [he])
  refine (hm.2 _ heK).lt_of_ne fun h0 => ?_
  have hp : 0 < c+1 := by linarith
  have hle : c * (1/(c+1)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]; linarith
  have ht := hm.2 _ (cap_test_point he hm.1 h0.symm (one_div_pos.mpr hp).le hle hK)
  rw [inner_sub_left,real_inner_smul_left,inner_self_one hm.1,← h0] at ht
  linarith [one_div_pos.mpr hp]

variable {J : Set ℝ} {Ks : ℝ → Set E} {M : ℝ → Set (E × E)}

/-- An interior point of the last body bounds the apertures of all the
earlier round caps away from zero. In the first exit argument the normal
at the exit is horizontal. -/
theorem uniform_test_point {t s : ℝ} (h : Nested J Ks M)
    (he : ‖e‖ = 1) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hcap : IsCap (Ks s) e) (hm : m ∈ polar (Ks t)) (hperp : ⟪e,m⟫ = 0)
    {y : E} (hy : ‖y‖ = 1) {r : ℝ} (hr : 0 < r)
    (hint : ∀ z ∈ polar (Ks t), r ≤ ⟪y,z⟫) :
    e - r • m ∈ Ks s := by
  obtain ⟨c,hc,hK⟩ := hcap
  have hyK : y ∈ Ks t := (h.body _ ht).closedHull y fun p hp =>
    hr.le.trans (hint _ ((h.body _ ht).supports _ hp))
  have hcy := (hK y).mp (h.nested _ hs _ ht hst hyK)
  have hlo : r ≤ ‖y - ⟪y,e⟫ • e‖ := by
    have hu := (le_abs_self _).trans (abs_real_inner_le_norm (y - ⟪y,e⟫ • e) m)
    rw [inner_sub_left,real_inner_smul_left,hperp,mul_zero,sub_zero,hm.1,mul_one] at hu
    exact (hint m hm).trans hu
  exact cap_test_point he hm.1 hperp hr.le
    ((mul_le_mul_of_nonneg_left hlo hc).trans (hcy.trans (le_one_inner hy he))) hK


variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {P N : ℝ → X → E} {t₀ : ℝ}

/-- The first time a supporting hemisphere fails to contain e in its
interior, located by compactness of the parameter space. -/
theorem first_contact {t : ℝ} (hJ : Convex ℝ J) (h₀ : t₀ ∈ J) (ht : t ∈ J)
    (hlt : t₀ ≤ t)
    (hN : ContinuousOn (fun p : ℝ × X => N p.1 p.2) (J ×ˢ Set.univ))
    (hM : ∀ s ∈ J, M s = Set.range (fun x => (P s x,N s x)))
    (hstart : HasPole (M t₀) e) (hbad : ¬ HasPole (M t) e) :
    ∃ r ∈ Ioc t₀ t, ∃ x : X, ⟪e,N r x⟫ ≤ 0 ∧ ∀ s ∈ Ico t₀ r, HasPole (M s) e := by
  let D := Icc t₀ t ×ˢ (Set.univ : Set X)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  have hc : Continuous (fun p : D => N p.val.1 p.val.2) :=
    continuousOn_iff_continuous_domRestrict.mp (hN.mono
      (show D ⊆ J ×ˢ Set.univ from fun _ hp =>
        ⟨hJ.ordConnected.out h₀ ht hp.1, hp.2⟩))
  let B : Set D := {p | ⟪e,N p.val.1 p.val.2⟫ ≤ 0}
  have hb : IsCompact B :=
    (isClosed_le (continuous_const.inner hc) continuous_const).isCompact
  have hn : B.Nonempty := by
    unfold HasPole at hbad
    push Not at hbad
    obtain ⟨p,hp,hpe⟩ := hbad
    rw [hM _ ht] at hp
    obtain ⟨x,rfl⟩ := hp
    exact ⟨⟨(t,x),⟨hlt,le_rfl⟩,mem_univ _⟩,hpe⟩
  obtain ⟨⟨⟨r,x⟩,hD⟩,hB,hmin⟩ := hb.exists_isMinOn hn
    (continuous_fst.comp continuous_subtypeVal).continuousOn
  change ⟪e,N r x⟫ ≤ 0 at hB
  have hr : r ∈ Icc t₀ t := hD.1
  have hr' : t₀ < r := by
    refine hr.1.lt_of_ne ?_
    rintro rfl
    exact hB.not_gt (hstart _ (by rw [hM _ h₀]; exact ⟨x,rfl⟩ : (P t₀ x,N t₀ x) ∈ M t₀))
  refine ⟨r,⟨hr',hr.2⟩,x,hB,?_⟩
  intro s hs p hp
  have hst : s ∈ Icc t₀ t := ⟨hs.1,hs.2.le.trans hr.2⟩
  rw [hM _ (hJ.ordConnected.out h₀ ht hst)] at hp
  obtain ⟨z,rfl⟩ := hp
  by_contra! hle
  exact hs.2.not_ge (hmin (show (⟨(s,z),hst,mem_univ _⟩ : D) ∈ B from hle))

/-- Once spherical symmetry is known at every time for which e is
interior, the same symmetry holds throughout the time interval. -/
theorem Nested.continue_caps (h : Nested J Ks M) (hJ : Convex ℝ J)
    (he : ‖e‖ = 1) (h₀ : t₀ ∈ J) (hstart : HasPole (M t₀) e)
    (hN : ContinuousOn (fun p : ℝ × X => N p.1 p.2) (J ×ˢ Set.univ))
    (hM : ∀ s ∈ J, M s = Set.range (fun x => (P s x,N s x)))
    (hround : ∀ s ∈ J, HasPole (M s) e → IsCap (Ks s) e) :
    ∀ t ∈ J, HasPole (M t) e ∧ IsCap (Ks t) e := by
  intro t ht
  suffices hh : HasPole (M t) e from ⟨hh,hround _ ht hh⟩
  rcases le_total t t₀ with hle|hle
  · intro p hp
    exact (hround _ h₀ hstart).polar_pos he
      (polar_anti (h.nested _ ht _ h₀ hle) ((h.body _ ht).supports _ hp))
  by_contra hbad
  obtain ⟨r,hr,x,hx,hgood⟩ := first_contact hJ h₀ ht hle hN hM hstart hbad
  have hjr : r ∈ J := hJ.ordConnected.out h₀ ht ⟨hr.1.le,hr.2⟩
  have hjs : Ico t₀ r ⊆ J := fun _ hs => hJ.ordConnected.out h₀ hjr ⟨hs.1,hs.2.le⟩
  have hp (s : ℝ) (hs : s ∈ J) : (P s x,N s x) ∈ M s := by
    rw [hM _ hs]
    exact ⟨x,rfl⟩
  have hn : Tendsto (fun s => N s x) (𝓝[<] r) (𝓝 (N r x)) := by
    have hc : ContinuousWithinAt (fun s => N s x) J r :=
      (hN.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz => ⟨hz,mem_univ x⟩)) r hjr
    exact hc.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsLT hr.1) hjs)
  have hz : ⟪e,N r x⟫ = 0 := by
    refine le_antisymm hx (ge_of_tendsto (tendsto_const_nhds.inner hn) ?_)
    filter_upwards [Ico_mem_nhdsLT hr.1] with s hs
    exact (hgood s hs _ (hp s (hjs hs))).le
  have hm : N r x ∈ polar (Ks r) := (h.body r hjr).supports _ (hp r hjr)
  obtain ⟨y,hy,ε,hε,hint⟩ := (h.body _ hjr).interior
  have hlim : 0 ≤ ⟪e - ε • N r x,N r x⟫ := by
    apply ge_of_tendsto (tendsto_const_nhds.inner hn)
    filter_upwards [Ico_mem_nhdsLT hr.1] with s hs
    have hcap := hround _ (hjs hs) (hgood s hs)
    exact ((h.body _ (hjs hs)).supports _ (hp s (hjs hs))).2 _
      (uniform_test_point h he (hjs hs) hjr hs.2.le hcap hm hz hy hε hint)
  rw [inner_sub_left, real_inner_smul_left, hz, inner_self_one hm.1] at hlim
  linarith

end AncientSphere

