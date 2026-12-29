import AncientSphere.SmoothFamily
import AncientSphere.ChartConnected
import AncientSphere.BundleRemark

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} [FiniteDimensional ℝ E] [NeZero n] [CompactSpace Y] [Nonempty Y]

/-- Remark 4.3. The velocity is positive by the strong maximum principle.
The reaction term in (2.1) excludes a vanishing principal curvature. -/
theorem remark_4_3_smooth (hn : 2 ≤ n) (hF : Assumption_1_1 F)
    (hhom : ∀ d, (∀ i, 0 < d i) → ∀ r : ℝ, 0 < r → F (r • d) = r * F d)
    (hconv : ConvexOn ℝ {d | ∀ i, 0 < d i} F)
    (hc : ContDiffOn ℝ 1 F (Ici 0))
    (f : SmoothConvex F K P N) (hm : f.moves)
    (hneq : ∃ t < 0, ¬ ∃ e : E, ‖e‖ = 1 ∧ range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}) :
    (∀ t < 0, ∀ y i, 0 < f.κ t y i) ∧
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  have hJ := (lemma_3_1_ii hF.speed hhom).1
  let g := f.family hm hJ
  let : ConnectedSpace Y := ClassicalSolution.connected f.dimension g.toClassicalSolution hJ
  exact g.remark_4_3 hn hF.speed hhom hconv hc hneq

end AncientSphere
