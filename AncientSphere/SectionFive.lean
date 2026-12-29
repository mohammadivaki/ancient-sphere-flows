module

public import AncientSphere.Coordinates
public import AncientSphere.RollingRadius

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


open AncientSphere.Graph Real
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x : E} {L : E ≃ₗᵢ[ℝ] E} {a b t : ℝ}


variable [CompactSpace X] {t₀ : ℝ}

/-- The bound near the left endpoint extends to each fixed earlier interval
by continuity on the intervening compact time interval. -/
theorem Embedded.uniform_past (f : Embedded F K M P N k) (hb : BoundedPast F k)
    (ht₀ : t₀ ∈ Round.times (diag F)) :
    ∃ H : ℝ, ∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ z, ∑ i, k t z i ≤ H := by
  obtain ⟨s,hs,A,hA⟩ := hb
  have hi : Icc s t₀ ⊆ Round.times (diag F) := (convex_times _).ordConnected.out hs ht₀
  let D := Icc s t₀ ×ˢ (univ : Set X)
  have hc : ContinuousOn (fun p : ℝ × X => ∑ i, k p.1 p.2 i) D := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (continuous_apply i).comp_continuousOn (f.kc.mono (prod_mono hi (Subset.refl _)))
  obtain ⟨B,hB⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hc).bddAbove
  refine ⟨max A B,?_⟩
  intro t ht hle z
  rcases le_total t s with h|h
  · exact (hA t ht h z).trans (le_max_left _ _)
  · exact le_trans (hB ⟨(t,z),⟨⟨h,hle⟩,mem_univ _⟩,rfl⟩) (le_max_right _ _)

variable [FiniteDimensional ℝ E] [NeZero n] [Nonempty X]
    (dim : Module.finrank ℝ E = n+2) (hF : Speed F)
    (f : ClassicalSolution F K P N k) (hH : pastLimsup F k < ⊤)
include dim hF f hH

/-- Lemma 5.2(1) with a single radius for all contact points and all
times up to any prescribed t₀ in the interval of the solution. -/
theorem lemma_5_2_i (ht : t₀ ∈ Round.times (diag F)) :
    ∃ R ∈ Ioo (0:ℝ) (π/2), ∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ i : X,
      ∃ c : E, ‖c‖ = 1 ∧ ⟪P t i,c⟫ = cos R ∧
        (∀ z : E, ‖z‖ = 1 → cos R < ⟪z,c⟫ → z ∈ interior (K t)) ∧
        (∀ z : E, ‖z‖ = 1 → cos R ≤ ⟪z,c⟫ → z ∈ K t ∧ (z ≠ P t i → z ∈ interior (K t))) := by
  obtain ⟨H,hB⟩ := f.embedded.uniform_past ((boundedPast_iff_limsup hF).mpr hH) ht
  have w := f.embedded.charts (by have := NeZero.pos n; omega)
  have h := w.nested hF dim ⟨t₀,ht⟩
  obtain ⟨R,hR,hr⟩ := h.rolling_radius ht (H := H)
    (fun t ht' hle => shape_bound (w.geometry hF) w.normal w.shape ht' (hB t ht' hle))
    (fun _ ht' _ he hi => w.radial ht' he hi)
  exact ⟨R,hR,fun t ht' hle i => hr t ht' hle (P t i,N t i) ⟨i,rfl⟩⟩

/-- Lemma 5.2(2) and Corollary 5.3 about any prescribed interior point.
The same graph functions occur in the derivative estimates and in the limit. -/
theorem lemma_5_2_ii_and_corollary_5_3 (ht₀ : t₀ ∈ Round.times (diag F))
    (he : ‖e‖ = 1) (hi : e ∈ interior (K t₀)) :
    ∃ (r : ℝ → E → ℝ) (B : ℝ), 0 < B ∧
      (∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ x ∈ equator e,
        r t x ∈ Ioo (0:ℝ) π ∧ arc e x (r t x) ∈ range (P t) ∧
        ∀ v, direction e x v → |grad (r t) x v| ≤ B ∧ |hess (r t) x v| ≤ B) ∧
      ∀ β ∈ Ioo (0:ℝ) 1, ConvergesC1Holder e
        (fun t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀} => r t.val)
        (fun x => ⨆ t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀}, r t.val x) atBot β := by
  obtain ⟨H,hB⟩ := f.embedded.uniform_past ((boundedPast_iff_limsup hF).mpr hH) ht₀
  have w := f.embedded.charts (by have := NeZero.pos n; omega)
  have bd := w.nested hF dim ⟨t₀,ht₀⟩
  have h := w.geometry hF
  obtain ⟨ε,hε,hp⟩ := pole_margin (bd.body _ ht₀) (w.compact ht₀)
    (e := e) (fun p hq => interior_polar_positive hi ((bd.body _ ht₀).supports p hq))
  obtain ⟨c⟩ := w.polar_charts e he (LinearIsometryEquiv.refl ℝ E)
  have hchart (t : ℝ) (ht : t ∈ Round.times (diag F)) (htt : t ≤ t₀) :
      t ∈ chartTimes (Round.times (diag F)) (normalGraph P N) e :=
    ⟨ht,fun p hq => hε.trans_le (hp _ (polar_anti (bd.nested _ ht _ ht₀ htt)
      ((bd.body _ ht).supports _ hq)))⟩
  have hgraph : ∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ z ∈ equator e,
      ∃ m : E, (arc e z (c.r t z),m) ∈ normalGraph P N t ∧ ⟪arc e z (c.r t z),m⟫ = 0 := by
    intro t ht htt z hz
    have hc := hchart t ht htt
    have heq : arc e z (c.r t z) = P t (c.label t z) := c.graph t hc z hz
    rw [heq]
    exact ⟨_, c.pair_mem h.image hc z, h.orth _ ht _⟩
  have hQ : ∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ z ∈ equator e, ∀ v, direction e z v →
      normalCurvature (c.r t) z (c.g t z) v ∈ Icc 0 H := by
    intro t ht htt z hz v hv
    have hc := hchart t ht htt
    obtain ⟨m,hm,hz'⟩ := hgraph t ht htt z hz
    have hp' := (bd.body _ ht).supports _ hm
    constructor
    · refine Graph.quotient_nonneg he hz hv (c.angle _ hc _ hz) (c.grad_nonneg hc hz)
        hp'.1 ?_ hz' (hc.2 _ hm) (c.grad_sq _ hc _ hz) (c.spatial _ hc _ hz)
      intro q hq
      exact hp'.2 _ (c.mem bd.body h.image hc hq)
    · have hs := c.curvatures h bd.body he hc hz
      exact (hs.upper dim he hz hv (h.nonneg _ ht _)).trans (hB _ ht htt _)
  have hc := bd.lemma_5_2_ii ht₀ he hε hp (fun t ht htt => c.angle t (hchart t ht htt))
    hgraph (g := c.g) (fun t ht htt => c.grad_sq t (hchart t ht htt))
    (fun t ht htt z hz v hv => (c.spatial t (hchart t ht htt) z hz v hv).1.self_of_nhds) hQ
  refine ⟨c.r,max ε⁻¹ (hessianBound ε H),(inv_pos.mpr hε).trans_le (le_max_left _ _),
    ?_,c.corollary_5_3 h bd dim ht₀ he hε hp hB⟩
  intro t ht htt z hz
  have hct := hchart t ht htt
  refine ⟨c.angle _ hct _ hz,⟨c.label t z,Eq.symm (c.graph _ hct _ hz)⟩,?_⟩
  intro v hv
  obtain ⟨hg,hh⟩ := (hc t ht htt z hz v hv).2.2.2.2
  exact ⟨hg.trans (le_max_left _ _),hh.trans (le_max_right _ _)⟩

/-- Theorem 5.4. The closed backward union is a hemisphere. In the
coordinates about its pole, the limiting graph of Corollary 5.3 is the
equator. No assumption on the speed at a zero principal curvature beyond
Assumption 1.1 is needed here. -/
theorem theorem_5_4 :
    ∃ e : E, ‖e‖ = 1 ∧ limitCone (Round.times (diag F)) K = {x : E | 0 ≤ ⟪x,e⟫} ∧
      ∃ t₀ ∈ Round.times (diag F), ∃ r : ℝ → E → ℝ,
        (∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ x ∈ equator e,
          r t x ∈ Ioo (0:ℝ) π ∧ arc e x (r t x) ∈ range (P t)) ∧
        ∃ U : E → ℝ, (∀ β ∈ Ioo (0:ℝ) 1, ConvergesC1Holder e
          (fun t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀} => r t.val) U atBot β) ∧
          (∀ x ∈ equator e, U x = π/2) ∧ (fun x => arc e x (U x)) '' equator e = equator e := by
  have hb := (boundedPast_iff_limsup hF).mpr hH
  have w := f.embedded.charts (by have := NeZero.pos n; omega)
  obtain ⟨e,he,hlim,hu⟩ := w.backward hF dim hb
  obtain ⟨s,hs,B,hB⟩ := hb
  have hn := (he s hs).1
  have bd := w.nested hF dim ⟨s,hs⟩
  obtain ⟨a,ha,ha'⟩ := bd.eventually_in hu (U := {m | 0 < ⟪e,m⟫})
    (isOpen_lt continuous_const (by fun_prop)) (by simp [hn])
  let t₀ := min a s
  have ht : t₀ ∈ Round.times (diag F) := min_rec (fun _ => ha) (fun _ => hs)
  have hi : ∀ m ∈ polar (K t₀), 0 < ⟪e,m⟫ := fun _ h => ha' _ ht (min_le_left _ _) h
  have hchart (t : ℝ) (ht' : t ∈ Round.times (diag F)) (hle : t ≤ t₀) :
      t ∈ chartTimes (Round.times (diag F)) (normalGraph P N) e :=
    ⟨ht',fun p hp => hi _ (polar_anti (bd.nested _ ht' _ ht hle) ((bd.body _ ht').supports _ hp))⟩
  obtain ⟨ε,hε,hmin⟩ := pole_margin (bd.body _ ht) (w.compact ht) (hchart t₀ ht le_rfl).2
  obtain ⟨c⟩ := w.polar_charts e hn (LinearIsometryEquiv.refl ℝ E)
  have h := w.geometry hF
  have hC := c.corollary_5_3 h bd dim ht hn hε hmin (H := B)
    (fun t ht' hle => hB _ ht' (hle.trans (min_le_right _ _)))
  let U := fun x => ⨆ t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀}, c.r t.val x
  have hU : ∀ x ∈ equator e, U x = π/2 :=
    limit_radius bd he hlim ht hi (r := c.r) (fun t ht' hs' => c.angle _ (hchart t ht' hs'))
      (fun t ht' hs' _ hx z => c.level h w.body (hchart t ht' hs') hx z)
  refine ⟨e,hn,hlim,t₀,ht,c.r,?_,U,hC,hU,?_⟩
  · intro t ht' hle x hx
    have hc := hchart t ht' hle
    exact ⟨c.angle _ hc _ hx,⟨c.label t x,Eq.symm (c.graph _ hc _ hx)⟩⟩
  · have hid (x : E) (hx : x ∈ equator e) : arc e x (U x) = x := by
      simp [arc,hU x hx]
    exact Set.image_congr (g := id) hid |>.trans (Set.image_id _)

end AncientSphere

