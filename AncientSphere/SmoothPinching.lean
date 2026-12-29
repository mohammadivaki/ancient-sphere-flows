import AncientSphere.SmoothFamily
import AncientSphere.ChartConnected
import AncientSphere.BundleTheorem
import AncientSphere.OrderedSpeed

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} [FiniteDimensional ℝ E] [NeZero n] [CompactSpace Y] [Nonempty Y]

/-- The two alternatives in Theorem 4.1, with the original time variable. -/
theorem theorem_4_1_smooth (hn : 2 ≤ n) (hF : Assumption_1_1 F)
    (hhom : ∀ d, (∀ i, 0 < d i) → ∀ r : ℝ, 0 < r → F (r • d) = r * F d)
    (hmono : StrictMonoOn F {k | ∀ i, 0 < k i})
    (f : SmoothConvex F K P N) (hm : f.moves)
    (hk : ∀ t < 0, ∀ y i, 0 < f.κ t y i)
    (hconv : ConvexOn ℝ {d | ∀ i, 0 < d i} F ∨
      ConcaveOn ℝ {d | ∀ i, 0 < d i} F ∧ ∃ c : ℝ, 0 < c ∧
        ∀ t < 0, ∀ y, ∑ i, f.κ t y i ≤ c * F (f.κ t y)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  have hJ := (lemma_3_1_ii hF.speed hhom).1
  let g := f.family hm hJ
  let : ConnectedSpace Y := ClassicalSolution.connected f.dimension g.toClassicalSolution hJ
  have hinc := hF.increasing hmono (hconv.imp_right And.left)
  rcases hconv with hc | ⟨hc,c,hc',hbound⟩
  · exact g.theorem_4_1 hn hF.speed (Or.inl rfl) hhom (by simpa using hc) hinc hk
      (c := 1) zero_le_one (by norm_num)
  · exact g.theorem_4_1 hn hF.speed (Or.inr rfl) hhom
      (by simpa [Pi.neg_def] using hc.neg) hinc hk hc'.le (fun _ => hbound)

end AncientSphere
