module

public import AncientSphere.Material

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

/-- Only boundary incidence is required here. Smoothness is proved below. -/
structure MeridianGraph (J : Set ℝ) (M : ℝ → Set (E × E)) (P : ℝ → X → E)
    (e : E) (L : E ≃ₗᵢ[ℝ] E) where
  r : ℝ → E → ℝ
  label : ℝ → E → X
  angle : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e, r t x ∈ Ioo (0:ℝ) π
  graph : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e, L (arc e x (r t x)) = P t (label t x)

variable [CompactSpace X]
variable (f : Embedded F K M P N k)
include f

lemma Embedded.unique_angle (ht : t ∈ chartTimes (Round.times (diag F)) M (L e))
    (he : ‖e‖ = 1) (hx : x ∈ equator e) :
    ∃! r : ℝ, r ∈ Ioo (0:ℝ) π ∧ L (arc e x r) ∈ range (P t) := by
  have hc : IsCompact (M t) := by
    rw [f.boundary _ ht.1]
    exact isCompact_range ((f.position.prodMk f.normal).comp_continuous (f := fun z => (t,z))
      (by fun_prop) (fun _ => ⟨ht.1,mem_univ _⟩))
  have ho : ∀ p ∈ M t, ⟪p.1,p.2⟫ = 0 := by
    rw [f.boundary _ ht.1]
    rintro _ ⟨i,rfl⟩
    exact f.tangent _ ht.1 i
  have h := polar_exists_unique (f.body _ ht.1) hc (f.covers _ ht.1) ho he L ht.2 hx
  have equiv (r : ℝ) : (∃ q ∈ M t, q.1 = L (arc e x r)) ↔ L (arc e x r) ∈ range (P t) := by
    rw [f.boundary _ ht.1]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,hi⟩
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,⟨i,rfl⟩,hi⟩
  simpa only [equiv] using h

theorem Embedded.graph_exists [Nonempty X] (he : ‖e‖ = 1) (L : E ≃ₗᵢ[ℝ] E) :
    Nonempty (MeridianGraph (Round.times (diag F)) M P e L) := by
  have h (s : ℝ) (v : E) : ∃ (r : ℝ) (i : X),
      s ∈ chartTimes (Round.times (diag F)) M (L e) → v ∈ equator e →
      r ∈ Ioo (0:ℝ) π ∧ L (arc e v r) = P s i := by
    by_cases h : s ∈ chartTimes (Round.times (diag F)) M (L e) ∧ v ∈ equator e
    · obtain ⟨r,hr,i,hi⟩ := (f.unique_angle h.1 he h.2).exists
      exact ⟨r,i,fun _ _ => ⟨hr,hi.symm⟩⟩
    · exact ⟨0,Classical.arbitrary X, fun hs hv => (h ⟨hs,hv⟩).elim⟩
  choose r l hl using h
  exact ⟨r,l,fun s hs v hv => (hl _ _ hs hv).1,fun s hs v hv => (hl _ _ hs hv).2⟩

namespace MeridianGraph
variable [FiniteDimensional ℝ E]
variable (c : MeridianGraph (Round.times (diag F)) M P e L) (he : ‖e‖ = 1)
include he

theorem local_extension (ht : t ∈ chartTimes (Round.times (diag F)) M (L e))
    (hx : x ∈ equator e) :
    ∃ r : ℝ × E → ℝ, ContDiffAt ℝ ∞ r (t,x) ∧
      ∀ᶠ z in 𝓝 (t,x), z.2 ∈ equator e → c.r z.1 z.2 = r z := by
  have hm : (P t (c.label t x),N t (c.label t x)) ∈ M t := by
    rw [f.boundary _ ht.1]
    exact ⟨_,rfl⟩
  obtain ⟨r,hr,_,hgraph⟩ := (f.defining _ ht.1 _).local_angle (L := L) (e := e)
    (ht.2 _ hm) (f.tangent _ ht.1 _) he hx (c.angle _ ht _ hx) (c.graph _ ht _ hx)
  refine ⟨r,hr,?_⟩
  have ho := open_chartTimes (Round.times_open _) f.normal f.boundary (L e)
  filter_upwards [hgraph,continuousAt_fst.eventually (ho.eventually_mem ht)] with z hz ht' hx'
  exact (f.unique_angle ht' he hx').unique
    ⟨c.angle _ ht' _ hx',_, (c.graph _ ht' _ hx').symm⟩ (hz hx')

theorem rc : ContinuousOn (Function.uncurry c.r)
    (chartTimes (Round.times (diag F)) M (L e) ×ˢ equator e) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  obtain ⟨r,hr,heq⟩ := c.local_extension f he ht hx
  apply hr.continuousAt.continuousWithinAt.congr_of_eventuallyEq _ (heq.self_of_nhds hx)
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
  exact hz hz'.2

theorem time (ht : t ∈ chartTimes (Round.times (diag F)) M (L e))
    (hx : x ∈ equator e) : DifferentiableAt ℝ (fun s => c.r s x) t := by
  obtain ⟨r,hr,heq⟩ := c.local_extension f he ht hx
  have hd : DifferentiableAt ℝ (fun s : ℝ => (s,x)) t := by fun_prop
  exact ((hr.differentiableAt (by simp)).comp t hd).congr_of_eventuallyEq
    ((hd.continuousAt.eventually heq).mono fun _ hz => hz hx)

theorem spatial (ht : t ∈ chartTimes (Round.times (diag F)) M (L e))
    (hx : x ∈ equator e) (v : E) (hv : direction e x v) :
    (∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ (along (c.r t) x v) z) ∧
    DifferentiableAt ℝ (deriv (along (c.r t) x v)) 0 := by
  obtain ⟨r,hr,heq⟩ := c.local_extension f he ht hx
  let G := fun z : ℝ => (t,arc x v z)
  have heq' : G 0 = (t,x) := by simp [G]
  have hc : ContDiff ℝ ∞ G := by unfold G arc; fun_prop
  have htend : Tendsto G (𝓝 0) (𝓝 (t,x)) := heq' ▸ hc.continuous.continuousAt.tendsto
  have hr' : ContDiffAt ℝ ∞ r (G 0) := by rwa [heq']
  have hh : ContDiffAt ℝ ∞ (along (c.r t) x v) 0 :=
    (hr'.comp _ hc.contDiffAt).congr_of_eventuallyEq
      ((htend.eventually heq).mono fun z hz => hz (arc_mem hx hv z))
  exact ⟨((hh.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hz =>
    hz.differentiableAt (by simp),
    (hh.derivWithin (m := 1) (by simp)).differentiableAt (by simp)⟩

/-- Recover the material parameter of a polar point continuously, using
compactness of the parameter space and injectivity of each immersion. -/
theorem label_continuous : ContinuousOn (Function.uncurry c.label)
    (chartTimes (Round.times (diag F)) M (L e) ×ˢ equator e) := by
  let S := chartTimes (Round.times (diag F)) M (L e) ×ˢ equator e
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_isClosed.mpr
  intro V hV
  let G := fun z : S => L (arc e z.val.2 (c.r z.val.1 z.val.2))
  have hr : Continuous (fun z : S => c.r z.val.1 z.val.2) :=
    continuousOn_iff_continuous_domRestrict.mp (c.rc f he)
  have hc : Continuous G := by unfold G arc; fun_prop
  have hp : Continuous (fun z : S × X => P z.1.val.1 z.2) :=
    f.position.comp_continuous (f := fun z : S × X => (z.1.val.1,z.2))
      (by fun_prop) (fun z => ⟨z.1.property.1.1,mem_univ _⟩)
  let A : Set (S × X) := {z | P z.1.val.1 z.2 = G z.1} ∩ Prod.snd ⁻¹' V
  have hA : IsClosed A :=
    (isClosed_eq hp (hc.comp continuous_fst)).inter (hV.preimage continuous_snd)
  have hh : S.domRestrict (Function.uncurry c.label) ⁻¹' V = Prod.fst '' A := by
    ext z
    have hz : G z = P z.val.1 (c.label z.val.1 z.val.2) :=
      c.graph _ z.property.1 _ z.property.2
    constructor
    · intro h
      exact ⟨(z,_),⟨hz.symm,h⟩,rfl⟩
    · rintro ⟨⟨z,i⟩,⟨h₁,h₂⟩,rfl⟩
      have hh := f.injective _ z.property.1.1 (show P z.val.1 i = _ from h₁.trans hz)
      change c.label z.val.1 z.val.2 ∈ V
      change i = c.label z.val.1 z.val.2 at hh
      rwa [← hh]
  rw [hh]
  exact isClosedMap_fst_of_compactSpace _ hA

end MeridianGraph
end AncientSphere

