module

public import AncientSphere.DefiningFunction
public import AncientSphere.Shape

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

/-- The material parametrization with the inward normal and principal frames. -/
structure Material (F : (Fin n → ℝ) → ℝ) (K : ℝ → Set E) (M : ℝ → Set (E × E))
    (P N : ℝ → X → E) (k : ℝ → X → Fin n → ℝ) : Prop where
  position : ContinuousOn (Function.uncurry P) (Round.times (diag F) ×ˢ univ)
  normal : ContinuousOn (Function.uncurry N) (Round.times (diag F) ×ˢ univ)
  normal_time : ∀ t ∈ Round.times (diag F), ∀ z, DifferentiableAt ℝ (fun s => N s z) t
  sphere : ∀ t ∈ Round.times (diag F), ∀ z, ‖P t z‖ = 1
  unit : ∀ t ∈ Round.times (diag F), ∀ z, ‖N t z‖ = 1
  tangent : ∀ t ∈ Round.times (diag F), ∀ z, ⟪P t z,N t z⟫ = 0
  boundary : ∀ t ∈ Round.times (diag F), M t = range (fun z => (P t z,N t z))
  body : ∀ t ∈ Round.times (diag F), Body (K t) (M t)
  covers : ∀ t ∈ Round.times (diag F), Covers (K t) (M t)
  convex : ∀ t ∈ Round.times (diag F), ∀ z i, 0 ≤ k t z i
  shape : TangentMap (Round.times (diag F)) M P N k
  motion : ∀ t ∈ Round.times (diag F), ∀ z,
    HasDerivAt (fun s => P s z) (F (k t z) • N t z) t


/-- Smooth embedded solution in material coordinates. The principal
curvatures are listed in increasing order. -/
structure Embedded (F : (Fin n → ℝ) → ℝ) (K : ℝ → Set E) (M : ℝ → Set (E × E))
    (P N : ℝ → X → E) (k : ℝ → X → Fin n → ℝ) : Prop extends Material F K M P N k where
  injective : ∀ t ∈ Round.times (diag F), Function.Injective (P t)
  defining : ∀ t ∈ Round.times (diag F), ∀ i, DefinedAt P N t i
  ordered : ∀ t ∈ Round.times (diag F), ∀ i, Monotone (k t i)
  kc : ContinuousOn (Function.uncurry k) (Round.times (diag F) ×ˢ univ)

end AncientSphere
