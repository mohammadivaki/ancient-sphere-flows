module

public import AncientSphere.AtlasConvergence
public import AncientSphere.StarShaped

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

variable [FiniteDimensional ℝ E] {y : E} {t₀ : ℝ}

/-- Identify a boundary point of the closed backward union with a point
on the uniform limit of the polar graphs from Corollary 5.3. -/
theorem Nested.boundary_limit (h : Nested J K M) (ht : t₀ ∈ J)
    (hy : ‖y‖ = 1) (hi : ∀ m ∈ polar (K t₀), 0 < ⟪y,m⟫)
    {r : ℝ → E → ℝ} (hr : ∀ t ∈ J, t ≤ t₀ → ∀ v ∈ equator y, r t v ∈ Ioo (0:ℝ) π)
    (hrep : ∀ t ∈ J, t ≤ t₀ → ∀ v ∈ equator y, ∀ z : ℝ, v + z • y ∈ K t ↔ cot (r t v) ≤ z)
    (hgraph : ∀ t ∈ J, t ≤ t₀ → ∀ v ∈ equator y, ∃ p ∈ M t, p.1 = arc y v (r t v))
    (hC : TendstoUniformlyOn (fun s : {t : ℝ // t ∈ J ∧ t ≤ t₀} => r s.val)
      (fun z => ⨆ s : {t : ℝ // t ∈ J ∧ t ≤ t₀}, r s.val z) atBot (equator y))
    (he : e ∈ poles J K) (hx : x ∈ limitCone J K) (hn : ‖x‖ = 1) (hxe : ⟪x,e⟫ = 0) :
    x ∈ closure (Prod.fst '' pastLift J M t₀) := by
  let I := {t : ℝ // t ∈ J ∧ t ≤ t₀}
  let : Nonempty I := ⟨⟨t₀,ht,le_rfl⟩⟩
  have hp := hi _ (he _ ht)
  have hxy : x ≠ y := by intro hh; rw [hh] at hxe; linarith
  have hxy' : x ≠ -y := by intro hh; rw [hh,inner_neg_left] at hxe; linarith
  obtain ⟨v,hv,a,ha,_,hax⟩ := HeightGraph.to_arc hy hn hxy hxy'
  rw [StarAbout.cotangent ha] at hax
  have hs := sin_pos_of_mem_Ioo ha
  have hzero : ⟪v,e⟫ + cot a * ⟪y,e⟫ = 0 := by
    rw [← hax,real_inner_smul_left,inner_add_left,real_inner_smul_left] at hxe
    exact (mul_eq_zero.mp hxe).resolve_left hs.ne'
  have hu (s : I) : r s.val v ≤ a := by
    obtain ⟨ht',hle⟩ := s.property
    rw [← cot_order ha (hr _ ht' hle _ hv)]
    have hh := (he _ ht').2 _ ((hrep _ ht' hle _ hv _).mpr le_rfl)
    rw [inner_add_left,real_inner_smul_left] at hh
    exact le_of_mul_le_mul_right (by linarith) hp
  have hb : BddAbove (range fun s : I => r s.val v) := ⟨a, by rintro _ ⟨s,rfl⟩; exact hu s⟩
  have heq : (⨆ s : I, r s.val v) = a := by
    refine le_antisymm (ciSup_le hu) ?_
    by_contra! hlt
    obtain ⟨b,hb',hba⟩ := exists_between hlt
    have h₀ := (hr _ ht le_rfl _ hv).1.trans_le (le_ciSup hb (⟨t₀,ht,le_rfl⟩ : I))
    have hbb : b ∈ Ioo (0:ℝ) π := ⟨h₀.trans hb',hba.trans ha.2⟩
    have hneg : ∀ m ∈ polar (limitCone J K), 0 ≤ ⟪v + cot a • y,m⟫ := by
      intro m hm
      have hh := hm.2 _ hx
      rw [← hax,real_inner_smul_left] at hh
      exact nonneg_of_mul_nonneg_right hh hs
    obtain ⟨t,ht',hle,hm⟩ := h.past_approx ht hi hneg (sub_pos.mpr (cot_strict hbb ha hba))
    rw [add_assoc,← add_smul,add_sub_cancel] at hm
    have hh := (cot_order (hr _ ht' hle _ hv) hbb).mp ((hrep _ ht' hle _ hv _).mp hm)
    exact hb'.not_ge (hh.trans (le_ciSup hb (⟨t,ht',hle⟩ : I)))
  have htend : Tendsto (fun s : I => r s.val v) atBot (𝓝 a) := by
    rw [← heq]
    exact hC.tendsto_at hv
  have hc : Continuous (arc y v) := by unfold arc; fun_prop
  rw [← hax,← StarAbout.cotangent ha]
  apply mem_closure_of_tendsto ((hc.tendsto a).comp htend)
  filter_upwards with s
  obtain ⟨p,hp',hp''⟩ := hgraph _ s.property.1 s.property.2 _ hv
  exact ⟨p,⟨s.val,s.property.1,s.property.2,hp'⟩,hp''⟩

end AncientSphere

