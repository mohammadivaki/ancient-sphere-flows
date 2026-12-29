module

public import AncientSphere.Assumptions
public import AncientSphere.SectionFive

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

/-- Theorem 1.2 in the journal version. The coordinate partial derivatives
of the speed need only be nonnegative on the open cone. The alternative
in (ii) concerns the closed cone. -/
theorem theorem_1_2_journal [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X] [Nonempty X]
    (dim : Module.finrank ℝ E = n+2) (hF : Assumption_1_1 F)
    (f : ClassicalSolution F K P N k) (hH : pastLimsup F k < ⊤)
    (reg : (∀ t ∈ Round.times (diag F), ∀ z i, 0 < k t z i) ∨ ContDiffOn ℝ 1 F (Ici 0)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ t ∈ Round.times (diag F),
      ∃ r ∈ Ioc (0:ℝ) (π/2), range (P t) = geodesicSphere e r :=
  theorem_1_2_coordinates dim hF.speed f hH reg

end AncientSphere

