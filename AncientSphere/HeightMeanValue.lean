module

public import AncientSphere.Speed

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph

/-- A common Lipschitz bound controls the derivative on the closed interval.
At an endpoint the derivative is taken from within the interval. -/
theorem height_deriv_le {Φ : ℝ → ℝ} {a b Λ x : ℝ}
    (h : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, y ≤ z → |Φ z - Φ y| ≤ Λ * (z-y))
    (hab : a < b) (hx : x ∈ Icc a b) (hd : DifferentiableWithinAt ℝ Φ (Icc a b) x) :
    derivWithin Φ (Icc a b) x ≤ Λ := by
  have : (𝓝[Icc a b \ {x}] x).NeBot :=
    accPt_principal_iff_clusterPt.mp ((uniqueDiffOn_Icc hab x hx).accPt)
  apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rcases lt_or_gt_of_ne (show z ≠ x from hz.2) with hlt | hlt
  · rw [slope_comm,slope_def_field,div_le_iff₀ (sub_pos.mpr hlt)]
    exact (le_abs_self _).trans (h z hz.1 x hx hlt.le)
  · rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hlt)]
    exact (le_abs_self _).trans (h x hx z hz.1 hlt.le)

/-- The mean value theorem applied in the first height variable in (6.4). -/
theorem height_mean_value {Φ : ℝ → ℝ} {a b Λ : ℝ} (hab : a < b)
    (hd : DifferentiableOn ℝ Φ (Icc a b))
    (hb : ∀ z ∈ Icc a b, derivWithin Φ (Icc a b) z < Λ) :
    Φ b - Φ a < Λ * (b-a) := by
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope Φ hab hd.continuousOn (hd.mono Ioo_subset_Icc_self)
  have h := hb z (Ioo_subset_Icc_self hz)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2),he] at h
  exact (div_lt_iff₀ (sub_pos.mpr hab)).mp h

end Graph
end AncientSphere
