module

public import AncientSphere.Early
public import AncientSphere.Material
public import AncientSphere.LimitGraph
public import AncientSphere.Shape
public import AncientSphere.AtlasConvergence

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open AncientSphere.Graph Real

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x : E} {L : E ≃ₗᵢ[ℝ] E} {a b t : ℝ}

lemma pole_margin {D : Set E} {B : Set (E × E)} (h : Body D B) (hc : IsCompact B)
    (hin : HasPole B e) : ∃ ε : ℝ, 0 < ε ∧ ∀ m ∈ polar D, ε ≤ ⟪e,m⟫ := by
  have hn : B.Nonempty := by
    obtain ⟨m,hm⟩ := h.proper
    by_contra he
    have := hm.2 (-m) (h.closedHull _ (fun p hp => (he ⟨p,hp⟩).elim))
    simp [hm.1] at this
    linarith
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn (f := fun q => ⟪e,q.2⟫) (by fun_prop)
  refine ⟨⟪e,p.2⟫,hin _ hp,?_⟩
  intro m hm
  have hK : e - ⟪e,p.2⟫ • m ∈ D := by
    apply h.closedHull
    intro q hq
    rw [inner_sub_left,real_inner_smul_left]
    have hle : ⟪e,p.2⟫ ≤ ⟪e,q.2⟫ := hmin hq
    nlinarith [hin _ hp,le_one_inner hm.1 (h.supports _ hq).1]
  have := hm.2 _ hK
  rw [inner_sub_left,real_inner_smul_left,inner_self_one hm.1] at this
  linarith



lemma convex_times (f : ℝ → ℝ) : Convex ℝ (Round.times f) := by
  apply OrdConnected.convex
  exact ⟨fun _ ha _ hb _ hz => Round.times_mono ha hz.1 (hz.2.trans_lt hb.1)⟩


/-- A classical convex solution in the unit sphere, in material and geodesic polar
coordinates. M is the lift of the boundary by its inward unit normal, and K the
cone over the enclosed body. The time variable is that of Definition 3.3. -/
structure Flow (F : (Fin n → ℝ) → ℝ) (K : ℝ → Set E) (M : ℝ → Set (E × E))
    (P N : ℝ → X → E) (k : ℝ → X → Fin n → ℝ) : Prop extends Material F K M P N k where
  polar_charts : ∀ e : E, ‖e‖ = 1 → ∀ L : E ≃ₗᵢ[ℝ] E,
    Nonempty (PolarChart (Round.times (diag F)) M P N k e L)

/-- Either strict convexity, or C¹ regularity on the closed curvature cone. -/
def Regular (F : (Fin n → ℝ) → ℝ) (k : ℝ → X → Fin n → ℝ) :=
  (∀ t ∈ Round.times (diag F), ∀ z i, 0 < k t z i) ∨ ContDiffOn ℝ 1 F (Ici 0)

/-- Finiteness of the backward limsup of the maximum of the mean curvature. -/
def BoundedPast (F : (Fin n → ℝ) → ℝ) (k : ℝ → X → Fin n → ℝ) :=
  ∃ t₀ ∈ Round.times (diag F), ∃ H : ℝ,
    ∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ z, ∑ i, k t z i ≤ H

namespace Flow

variable [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X] [Nonempty X]
  (f : Flow F K M P N k) (hF : Speed F) (dim : Module.finrank ℝ E = n+2)
  (reg : Regular F k)

include f

omit [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X] [Nonempty X] in
theorem geometry (hF : Speed F) : OuterGeometry F M P N k :=
  f.shape.outerGeometry hF f.position f.boundary f.sphere f.unit f.tangent f.convex f.motion

omit [FiniteDimensional ℝ E] [NeZero n] [Nonempty X] in
theorem compact (ht : t ∈ Round.times (diag F)) : IsCompact (M t) := by
  rw [f.boundary _ ht]
  apply isCompact_range
  exact (f.position.prodMk f.normal).comp_continuous (f := fun z => (t,z))
    (by fun_prop) (fun _ => ⟨ht,mem_univ _⟩)

omit [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X] [Nonempty X] in
theorem radial (ht : t ∈ Round.times (diag F)) (he : ‖e‖ = 1) (hi : HasPole (M t) e) :
    Radial (M t) e := by
  obtain ⟨c⟩ := f.polar_charts e he (LinearIsometryEquiv.refl ℝ E)
  intro x hx
  have hh : t ∈ chartTimes (Round.times (diag F)) M e := ⟨ht,hi⟩
  exact ⟨_,c.pair_mem f.boundary hh x,_,c.angle t hh x hx,(c.graph t hh x hx).symm⟩

include hF dim reg

omit reg [Nonempty X] in
/-- The polar radii decrease by (2.5), also where some principal curvatures vanish. -/
theorem nested (hne : (Round.times (diag F)).Nonempty) :
    Nested (Round.times (diag F)) K M := by
  have hd : 3 ≤ Module.finrank ℝ E := by have := NeZero.pos n; omega
  apply nested_of_graphs (convex_times _) hne f.body f.normal f.boundary
  intro e he a b hab hs hp
  obtain ⟨w⟩ := f.polar_charts e he (LinearIsometryEquiv.refl ℝ E)
  have hg := f.geometry hF
  have hc : Icc a b ⊆ chartTimes (Round.times (diag F)) M e := fun _ h => ⟨hs h,hp _ h⟩
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  refine nested_of_radii (r := w.r) (fun _ ht _ hx z => w.level hg f.body (hc ht) hx z)
    (fun _ ht => w.angle _ (hc ht)) ?_ he hab (f.body _ (hs ha)) (f.body _ (hs hb))
    (hp _ ha) (hp _ hb)
  intro x hx
  let d := fun s => - F (k s (w.label s x)) * slopeFactor (w.r s x) (w.g s x)
  have hder (s : ℝ) (ht : s ∈ Icc a b) : HasDerivAt (fun t => w.r t x) (d s) s :=
    w.equation hg f.body hd f.normal f.normal_time he (hc ht) hx
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun s ht => (hder s ht).continuousAt.continuousWithinAt) (f' := d)
    (fun s ht => (hder s (interior_subset ht)).hasDerivWithinAt) ?_
  intro s ht
  have hi := interior_subset ht
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hF.nonneg (hg.nonneg _ (hs hi) _)))
    (zero_le_one.trans (factor_one (sin_pos_of_mem_Ioo (w.angle _ (hc hi) _ hx))
      (w.grad_nonneg (hc hi) hx)))

omit reg in
/-- The backward limit of the enclosed regions is a closed hemisphere. -/
theorem backward (hH : BoundedPast F k) :
    ∃ e ∈ poles (Round.times (diag F)) K,
      limitCone (Round.times (diag F)) K = {x : E | 0 ≤ ⟪x,e⟫} ∧
      ∀ m ∈ poles (Round.times (diag F)) K, m = e := by
  obtain ⟨t₀,ht₀,H,hB⟩ := hH
  have h := f.nested hF dim ⟨t₀,ht₀⟩
  have hg := f.geometry hF
  refine h.theorem_5_4 ht₀ (H := H) (fun t ht hle => shape_bound hg f.normal f.shape ht
    (hB t ht hle)) (fun _ ht _ he hi => f.radial ht he hi) ?_ (hg.noCap ht₀)
  obtain ⟨y,hy,ε,hε,hmin⟩ := (f.body _ ht₀).interior
  obtain ⟨c⟩ := f.polar_charts y hy (LinearIsometryEquiv.refl ℝ E)
  have hc := c.corollary_5_3 hg h dim ht₀ hy hε hmin hB (1/2) (by constructor <;> norm_num)
  have hi := fun m hm => hε.trans_le (hmin m hm)
  have hh (t : ℝ) (ht : t ∈ Round.times (diag F)) (hle : t ≤ t₀) :
      t ∈ chartTimes (Round.times (diag F)) M y :=
    ⟨ht,fun p hp => hi _ (polar_anti (h.nested _ ht _ ht₀ hle) ((f.body _ ht).supports p hp))⟩
  intro e he x hx hn hxe
  refine h.boundary_limit ht₀ hy hi (r := c.r) (fun t ht hle => c.angle _ (hh t ht hle))
    (fun t ht hle _ hv z => c.level hg f.body (hh t ht hle) hv z) ?_ hc.1 he hx hn hxe
  intro t ht hle v hv
  exact ⟨_,c.pair_mem f.boundary (hh t ht hle) v,(c.graph _ (hh t ht hle) v hv).symm⟩

end Flow
end AncientSphere
