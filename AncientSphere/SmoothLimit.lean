module

public import AncientSphere.SmoothConvex

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


open AncientSphere.Graph Real

variable [FiniteDimensional ℝ E] {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {K : ℝ → Set E} {P N : ℝ → X → E}
    {F : (Fin n → ℝ) → ℝ} {e : E} {t₀ : ℝ}
    (hF : Assumption_1_1 F) (f : SmoothConvex F K P N) (hm : f.moves)
    (hH : pastLimsup F f.κ < ⊤)
include hF f hm hH

/-- Lemma 5.2(1) with a single radius for all contact points and all
times up to any prescribed t₀ in the interval of the solution. -/
theorem lemma_5_2_i_smooth (ht : t₀ ∈ Round.times (diag F)) :
    ∃ R ∈ Ioo (0:ℝ) (π/2), ∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ i : X,
      ∃ c : E, ‖c‖ = 1 ∧ ⟪P t i,c⟫ = cos R ∧
        (∀ z : E, ‖z‖ = 1 → cos R < ⟪z,c⟫ → z ∈ interior (K t)) ∧
        (∀ z : E, ‖z‖ = 1 → cos R ≤ ⟪z,c⟫ → z ∈ K t ∧ (z ≠ P t i → z ∈ interior (K t))) :=
  lemma_5_2_i f.dimension hF.speed (f.convexSolution hm).classical hH ht

/-- Lemma 5.2(2) and Corollary 5.3 about any prescribed interior point.
The same graph functions occur in the derivative estimates and in the limit. -/
theorem lemma_5_2_ii_and_corollary_5_3_smooth (ht₀ : t₀ ∈ Round.times (diag F))
    (he : ‖e‖ = 1) (hi : e ∈ interior (K t₀)) :
    ∃ (r : ℝ → E → ℝ) (B : ℝ), 0 < B ∧
      (∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ x ∈ equator e,
        r t x ∈ Ioo (0:ℝ) π ∧ arc e x (r t x) ∈ range (P t) ∧
        ∀ v, direction e x v → |grad (r t) x v| ≤ B ∧ |hess (r t) x v| ≤ B) ∧
      ∀ β ∈ Ioo (0:ℝ) 1, ConvergesC1Holder e
        (fun t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀} => r t.val)
        (fun x => ⨆ t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀}, r t.val x) atBot β :=
  lemma_5_2_ii_and_corollary_5_3 f.dimension hF.speed (f.convexSolution hm).classical hH ht₀ he hi

/-- Theorem 5.4. The closed backward union is a hemisphere. In the
coordinates about its pole, the limiting graph of Corollary 5.3 is the
equator. No assumption on the speed at a zero principal curvature beyond
Assumption 1.1 is needed here. -/
theorem theorem_5_4_smooth :
    ∃ e : E, ‖e‖ = 1 ∧ limitCone (Round.times (diag F)) K = {x : E | 0 ≤ ⟪x,e⟫} ∧
      ∃ t₀ ∈ Round.times (diag F), ∃ r : ℝ → E → ℝ,
        (∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ x ∈ equator e,
          r t x ∈ Ioo (0:ℝ) π ∧ arc e x (r t x) ∈ range (P t)) ∧
        ∃ U : E → ℝ, (∀ β ∈ Ioo (0:ℝ) 1, ConvergesC1Holder e
          (fun t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀} => r t.val) U atBot β) ∧
          (∀ x ∈ equator e, U x = π/2) ∧ (fun x => arc e x (U x)) '' equator e = equator e :=
  theorem_5_4 f.dimension hF.speed (f.convexSolution hm).classical hH

end AncientSphere
