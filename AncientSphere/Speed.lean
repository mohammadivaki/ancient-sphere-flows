module

public import AncientSphere.MixedForm

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real
open scoped NNReal ContDiff

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ}

/-- Assumption 1.1. We use its order formulation, including the boundary by continuity. -/
structure Speed (F : (Fin n → ℝ) → ℝ) : Prop where
  symmetric : ∀ (k : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), F (k ∘ σ) = F k
  zero : F 0 = 0
  pos : ∀ k, (∀ i, 0 < k i) → 0 < F k
  mono : MonotoneOn F (Ici 0)
  cont : ContinuousOn F (Ici 0)
  smooth : ContDiffOn ℝ ∞ F {k | ∀ i, 0 < k i}

namespace Speed
lemma nonneg (h : Speed F) {k : Fin n → ℝ} (hk : 0 ≤ k) : 0 ≤ F k :=
  h.zero ▸ h.mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hk) hk

/-- On a compact cylinder, either the principal curvatures stay in the open cone
or the speed is continuously differentiable up to the boundary. -/
theorem compact_lipschitz (h : Speed F) [NeZero n] {X : Type*} [TopologicalSpace X]
    {D : Set X} (hd : IsCompact D) (hne : D.Nonempty) {k : X → Fin n → ℝ}
    (hc : ContinuousOn k D) (hk : ∀ x ∈ D, 0 ≤ k x)
    (hreg : (∀ x ∈ D, ∀ i, 0 < k x i) ∨ ContDiffOn ℝ 1 F (Ici 0)) :
    ∃ (L : ℝ≥0) (K : ℝ), 0 ≤ K ∧
      (∀ x ∈ D, ∀ i, k x i ≤ K) ∧ (∀ x ∈ D, F (k x) ≤ K) ∧
      ∀ x ∈ D, ∀ y ∈ D, ∀ δ : ℝ, 0 ≤ δ → (∀ i, k x i ≤ k y i + δ) →
        F (k x) ≤ F (k y) + L * δ := by
  let S := (fun p : X × Fin n => k p.1 p.2) '' (D ×ˢ univ)
  have hS : IsCompact S := by
    have hEq : S = ⋃ i, (fun x => k x i) '' D := by
      ext z
      simp only [S,mem_image,Prod.exists,mem_prod,mem_univ,and_true,mem_iUnion]
      exact exists_comm
    rw [hEq]
    exact isCompact_iUnion fun i => hd.image_of_continuousOn
      ((continuous_apply i).comp_continuousOn hc)
  have hn : S.Nonempty := (hne.prod univ_nonempty).image _
  obtain ⟨a,⟨⟨x,i⟩,hx,rfl⟩,hmin⟩ := hS.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨b,hb,hmax⟩ := hS.exists_isMaxOn hn continuous_id.continuousOn
  let A : Fin n → ℝ := fun _ => k x i
  let B : Fin n → ℝ := fun _ => b
  have hA : 0 ≤ A := fun _ => hk x hx.1 i
  have hbox (z : X) (hz : z ∈ D) : k z ∈ Icc A B := by
    have mem (j : Fin n) : k z j ∈ S := ⟨(z,j),⟨hz,mem_univ _⟩,rfl⟩
    exact ⟨fun j => hmin (mem j), fun j => hmax (mem j)⟩
  have hB := (hk x hx.1).trans (hbox x hx.1).2
  have hdiff : ContDiffOn ℝ 1 F (Icc A B) := by
    rcases hreg with hpos|hr
    · exact (h.smooth.of_le (by simp)).mono fun z hz j => (hpos x hx.1 i).trans_le (hz.1 j)
    · exact hr.mono fun z hz => hA.trans hz.1
  obtain ⟨L,hL⟩ := hdiff.exists_lipschitzOnWith one_ne_zero (convex_Icc A B) isCompact_Icc
  refine ⟨L,max b (F B),le_trans (show 0 ≤ b from hB 0) (le_max_left _ _),
    fun z hz j => le_trans ((hbox z hz).2 j) (le_max_left _ _),
    fun z hz => le_trans (h.mono (hk _ hz) hB (hbox _ hz).2) (le_max_right _ _),?_⟩
  intro z hz y hy δ hδ hxy
  let u := k z ⊔ k y
  have hu : u ∈ Icc A B := ⟨le_trans (hbox z hz).1 le_sup_left,
    sup_le (hbox z hz).2 (hbox y hy).2⟩
  have hdist : dist u (k y) ≤ δ := by
    rw [dist_pi_le_iff hδ]
    intro j
    rw [Real.dist_eq]
    change |max (k z j) (k y j) - k y j| ≤ δ
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _)),sub_le_iff_le_add]
    exact max_le (by linarith [hxy j]) (by linarith)
  have hstep := (hL.dist_le_mul u hu _ (hbox y hy)).trans
    (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  rw [Real.dist_eq] at hstep
  have hm : F (k z) ≤ F u := h.mono (hk _ hz) (hA.trans hu.1) le_sup_left
  linarith [(le_abs_self _).trans hstep]

end Speed
end AncientSphere

