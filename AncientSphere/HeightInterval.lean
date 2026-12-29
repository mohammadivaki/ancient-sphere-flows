module

public import AncientSphere.HeightDerivative

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph
open Real
variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a b d B t y z : ℝ} {e x : E}
  {u : Solution F e a b} [FiniteDimensional ℝ E]

theorem height_cylinder (u : Solution F e a b) (hne : (Icc a b ×ˢ equator e).Nonempty)
    (hd : 0 < d) (hd' : d ≤ π/4) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x ∈ equator e, u.r t x ≤ π/2 → Heights u t x d B := by
  let D := Icc a b ×ˢ equator e
  have hs := sin_pos_of_pos_of_lt_pi hd (by linarith [pi_pos])
  have hc : ContinuousOn (fun p => slopeFactor d (u.g p.1 p.2)) D :=
    (continuousOn_const.add u.gc).sqrt.div continuousOn_const (fun _ _ => hs.ne')
  obtain ⟨p,_,hp⟩ := (isCompact_Icc.prod (compact_equator e)).exists_isMaxOn hne hc
  refine ⟨max (sin d)⁻¹ (slopeFactor d (u.g p.1 p.2)),
    (inv_pos.mpr hs).trans_le (le_max_left _ _),fun s ht y hx hu =>
    ⟨ht,hx,hu,hd,(inv_pos.mpr hs).trans_le (le_max_left _ _),?_,?_⟩⟩
  · rw [← div_le_iff₀ hs,one_div]
    exact le_max_left _ _
  · exact (hp (a := (s,y)) ⟨ht,hx⟩).trans (le_max_right _ _)

/-- Equation (6.4) and the mean value estimate on its subinterval. -/
theorem eq_6_4 {Φ : ℝ → ℝ} {Λ : ℝ} (hd : d ≤ a) (hab : a < b)
    (hf : DifferentiableOn ℝ Φ (Icc d b))
    (hb : ∀ z ∈ Icc d b, derivWithin Φ (Icc d b) z < Λ) :
    Icc a b ⊆ Icc d b ∧ Φ b - Φ a < Λ * (b-a) := by
  have hi : Icc a b ⊆ Icc d b := Icc_subset_Icc hd le_rfl
  refine ⟨hi,height_mean_value hab (hf.mono hi) ?_⟩
  intro z hz
  rw [((hf z (hi hz)).hasDerivWithinAt.mono hi).derivWithin (uniqueDiffOn_Icc hab z hz)]
  exact hb _ (hi hz)

end Graph
end AncientSphere
