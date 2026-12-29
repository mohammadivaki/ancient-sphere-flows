module

public import AncientSphere.SmoothConvex
public import AncientSphere.ChartPatch

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open AncientSphere.Bundle

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {P N : ℝ → Y → E} {K : ℝ → Set E}
  {F : (Fin n → ℝ) → ℝ} [FiniteDimensional ℝ E] [NeZero n] [CompactSpace Y] [Nonempty Y]

theorem SmoothConvex.family (f : SmoothConvex F K P N) (hm : f.moves)
    (hJ : Round.times (diag F) = Iio 0) : Family F K P N f.κ := by
  let g := (f.convexSolution hm).classical
  have hc : ∀ t < 0, Continuous (P t) := by
    intro t ht
    have h : t ∈ Round.times (diag F) := by rwa [hJ]
    rw [← continuousOn_univ]
    exact g.position.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨h,hx⟩)
  have hi : ∀ t < 0, Function.Injective (P t) := fun s hs => g.injective _ (by rwa [hJ])
  exact ⟨g,LocalChart.patches (hJ ▸ f.charts) hc hi⟩

end AncientSphere
