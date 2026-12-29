module

public import AncientSphere.Rolling

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A spherical body is represented by its cone. Its boundary normals point inward. -/
structure Body (K : Set E) (M : Set (E × E)) : Prop where
  boundary : ∀ p ∈ M, p.1 ∈ K
  supports : ∀ p ∈ M, p.2 ∈ polar K
  closedHull : ∀ x : E, (∀ p ∈ M, 0 ≤ ⟪x,p.2⟫) → x ∈ K
  proper : (polar K).Nonempty
  interior : ∃ y : E, ‖y‖ = 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ m ∈ polar K, ε ≤ ⟪y,m⟫

lemma polar_anti {K L : Set E} (h : K ⊆ L) : polar L ⊆ polar K :=
  fun _ hm => ⟨hm.1,fun x hx => hm.2 x (h hx)⟩

variable [FiniteDimensional ℝ E]

lemma compact_polar (K : Set E) : IsCompact (polar K) := by
  have he : polar K = Metric.sphere 0 1 ∩ ⋂ x : K, {m : E | 0 ≤ ⟪x.val,m⟫} := by
    ext z
    simp [polar]
  rw [he]
  exact (isCompact_sphere _ _).inter_right
    (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))

/-- The polar caps grow as the bodies contract. -/
structure Nested (J : Set ℝ) (K : ℝ → Set E) (M : ℝ → Set (E × E)) : Prop where
  exists_time : J.Nonempty
  body : ∀ t ∈ J, Body (K t) (M t)
  nested : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → K t ⊆ K s

/-- Supporting hemispheres of the backward limit. -/
def poles (J : Set ℝ) (K : ℝ → Set E) := {e : E | ∀ t ∈ J, e ∈ polar (K t)}

namespace Nested
variable {J : Set ℝ} {K : ℝ → Set E} {M : ℝ → Set (E × E)}

theorem exists_pole_in (h : Nested J K M) {C : Set E} (hc : IsClosed C)
    (hex : ∀ t ∈ J, (polar (K t) ∩ C).Nonempty) : (poles J K ∩ C).Nonempty := by
  let : Nonempty J := h.exists_time.to_subtype
  let P (t : J) := polar (K t) ∩ C
  have hd : Directed (· ⊇ ·) P := by
    intro s t
    rcases le_total s.val t.val with hst|hts
    · exact ⟨s,Subset.rfl,fun _ hp => ⟨polar_anti
        (h.nested _ s.property _ t.property hst) hp.1,hp.2⟩⟩
    · exact ⟨t,fun _ hp => ⟨polar_anti
        (h.nested _ t.property _ s.property hts) hp.1,hp.2⟩,Subset.rfl⟩
  have hcomp (t : J) : IsCompact (P t) := (compact_polar _).inter_right hc
  obtain ⟨m,hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    P hd (fun t => hex _ t.property) hcomp (fun t => (hcomp t).isClosed)
  obtain ⟨t,ht⟩ := h.exists_time
  exact ⟨m,(fun s hs => (mem_iInter.mp hm ⟨s,hs⟩).1),(mem_iInter.mp hm ⟨t,ht⟩).2⟩

theorem exists_pole (h : Nested J K M) : (poles J K).Nonempty := by
  simpa using h.exists_pole_in isClosed_univ
    (by intro t ht; simpa using (h.body t ht).proper)

/-- Uniform backward convergence of all supporting poles once the limiting pole is unique. -/
theorem eventually_in (h : Nested J K M) {e : E} (hu : ∀ m ∈ poles J K, m = e)
    {U : Set E} (ho : IsOpen U) (he : e ∈ U) :
    ∃ t ∈ J, ∀ s ∈ J, s ≤ t → polar (K s) ⊆ U := by
  suffices ∃ t ∈ J, polar (K t) ⊆ U by
    obtain ⟨t,ht,hsub⟩ := this
    exact ⟨t,ht,fun s hs hst => (polar_anti (h.nested s hs t ht hst)).trans hsub⟩
  by_contra! hbad
  obtain ⟨m,hm,hmc⟩ := h.exists_pole_in ho.isClosed_compl (by
    intro t ht
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (hbad t ht)
    exact ⟨x,hx,hx'⟩)
  exact hmc ((hu _ hm).symm ▸ he)

end Nested
end AncientSphere
