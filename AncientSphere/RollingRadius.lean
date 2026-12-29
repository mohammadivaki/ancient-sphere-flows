module

public import AncientSphere.SphericalLimit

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

/-- The uniform radius in Lemma 5.2(1). The open ball is in the
interior of the enclosed body and the closed ball touches the boundary
only at the given point. A spherical cap is given by the cosine of its
geodesic radius. -/
theorem Nested.rolling_radius {t₀ H : ℝ} (h : Nested J K M) (ht : t₀ ∈ J)
    (hb : ∀ t ∈ J, t ≤ t₀ → NormalLift (M t) H)
    (hgraph : ∀ t ∈ J, ∀ y : E, ‖y‖ = 1 → HasPole (M t) y → Radial (M t) y) :
    ∃ R ∈ Ioo (0:ℝ) (π/2), ∀ t ∈ J, t ≤ t₀ → ∀ p ∈ M t,
      ∃ c : E, ‖c‖ = 1 ∧ ⟪p.1,c⟫ = cos R ∧
        (∀ z : E, ‖z‖ = 1 → cos R < ⟪z,c⟫ → z ∈ interior (K t)) ∧
        (∀ z : E, ‖z‖ = 1 → cos R ≤ ⟪z,c⟫ → z ∈ K t ∧ (z ≠ p.1 → z ∈ interior (K t))) := by
  obtain ⟨B,hB,hroll⟩ := h.lemma_5_2_i ht hb hgraph
  let d := √(B^2+1)
  have hd : 0 < d := by unfold d; positivity
  have hp := div_pos hB hd
  have hl : B / d < 1 := (div_lt_one hd).mpr (lt_sqrt_of_sq_lt (by linarith))
  refine ⟨arccos (B/d),⟨arccos_pos.mpr hl,arccos_lt_pi_div_two.mpr hp⟩,?_⟩
  intro t ht' hle p hmem
  let c := d⁻¹ • (B • p.1 + p.2)
  have hn := hb _ ht' hle
  have hc : ‖B • p.1 + p.2‖ = d := by
    refine (sq_eq_sq₀ (norm_nonneg _) hd.le).mp ?_
    rw [norm_add_sq_real,norm_smul,hn.point _ hmem,hn.normal _ hmem,real_inner_smul_left,
      hn.orth _ hmem,Real.norm_of_nonneg hB.le]
    unfold d
    rw [sq_sqrt (by positivity)]
    ring
  have hx : ⟪p.1,c⟫ = B / d := by
    unfold c
    rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,inner_self_one (hn.point _ hmem),
      hn.orth _ hmem,mul_one,add_zero,inv_mul_eq_div]
  have hclosed (z : E) (hz : ‖z‖ = 1) (hs : B/d ≤ ⟪z,c⟫) :
      z ∈ K t ∧ (z ≠ p.1 → z ∈ interior (K t)) := by
    apply hroll _ ht' hle p hmem z hz
    unfold c at hs
    rwa [real_inner_smul_right,inv_mul_eq_div,div_le_div_iff_of_pos_right hd] at hs
  rw [cos_arccos (by linarith) hl.le]
  refine ⟨c,?_,hx,?_,hclosed⟩
  · rw [show c = d⁻¹ • (B • p.1 + p.2) from rfl,norm_smul,hc,
      Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_cancel₀ hd.ne']
  · intro z hz hlt
    apply (hclosed _ hz hlt.le).2
    rintro rfl
    exact hlt.ne hx.symm

end AncientSphere

