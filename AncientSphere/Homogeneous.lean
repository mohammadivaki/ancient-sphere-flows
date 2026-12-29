module

public import AncientSphere.Contracting
public import AncientSphere.SpectralConvexity

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Pinching Variation Real
variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
    {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → ℝ}

/-- Theorem 4.1 for the entire family. After the pinching argument each
slice is totally umbilic. The prescribed positive normal velocity then
gives strict contraction about one fixed center. -/
theorem theorem_4_1_family (hn : 2 ≤ n) {σ : ℝ}
    (H : NormalizedSpeed σ F) (hm : ∀ k, (∀ i, 0 < k i) → IncreasingAt F k)
    {k : ℝ → X → Fin n → ℝ} {h : ℝ → X → ℝ}
    (hk : ∀ t < 0, ∀ x i, 0 < k t x i) (hh : ∀ t < 0, ∀ x, 0 ≤ h t x)
    (hH : ∀ t < 0, ∀ x, h t x ≤ ∑ i, k t x i)
    (hdir : ∀ t < 0, ∀ x i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : σ = -1 → ∀ t < 0, ∀ x, ∑ i, k t x i ≤ c * F (k t x))
    (hcont : ContinuousOn (fun p : ℝ × X => error σ F k h p.1 p.2) (Iio 0 ×ˢ Set.univ))
    (he : ∀ t < 0, ∀ x, (∀ y, error σ F k h t y ≤ error σ F k h t x) →
      Nonempty (SpectralJet V E F k h t x))
    (lift : Y → X) {P N : ℝ → Y → E}
    (hchart : ∀ t < 0, PrincipalCharts (P t) (N t) (k t ∘ lift))
    (hclosed : ∀ t < 0, ClosedBoundary (P t) (N t))
    (hs : ∀ t < 0, ∀ y, DifferentiableAt ℝ (fun s => F (k s (lift y))) t)
    (hN : ∀ t < 0, ∀ y, DifferentiableAt ℝ (fun s => N s y) t)
    (hv : ∀ t < 0, ∀ y, HasDerivAt (fun s => P s y) (F (k t (lift y)) • N t y) t) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  obtain ⟨y₀⟩ := ‹ConnectedSpace Y›.toNonempty
  let G := fun t y => F (k t (lift y)) / n
  have he' : ∀ t < 0, ∀ x, (∀ y, error σ F k h t y ≤ error σ F k h t x) →
      Nonempty (EvolutionAt σ F k h t x) := by
    intro t ht x hx
    exact ((he t ht x hx).some.principal H (hk _ ht x) (hm _ (hk _ ht x))).evolution
  have hu (t : ℝ) (ht : t < 0) : ∀ y i, k t (lift y) i = G t y :=
    fun y => umbilic H hk hh hH hdir hc hb hcont he' ht (lift y)
  have heq (t : ℝ) (ht : t < 0) := (hchart t ht).locally_constant hn (G t) (hu t ht)
  refine contracting_spheres (r := fun t => G t y₀) (f := fun t => F (k t (lift y₀)))
    hclosed ?_ ?_ hN ?_ (fun _ ht => H.positive _ (hk _ ht _)) ?_
  · intro t ht
    rw [← hu t ht y₀ 0]
    exact hk t ht _ _
  · exact fun t ht => (hs _ ht _).div_const _
  · intro t ht y z
    obtain ⟨h₁,h₂⟩ := heq t ht
    have hh' := h₂.apply_eq_of_preconnectedSpace y z
    rw [h₁.apply_eq_of_preconnectedSpace y y₀,h₁.apply_eq_of_preconnectedSpace z y₀] at hh'
    exact hh'
  · intro t ht y
    have hy := (heq t ht).1.apply_eq_of_preconnectedSpace y₀ y
    have hp : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [(div_left_inj₀ hp).mp hy]
    exact hv _ ht y

end AncientSphere

