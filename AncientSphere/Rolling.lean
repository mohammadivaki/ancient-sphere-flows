module

public import Mathlib

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The oriented normal lift of a hypersurface, with the inward normal in the second slot.
The bound is on the quadratic form of the Weingarten operator. -/
structure NormalLift (M : Set (E × E)) (H : ℝ) : Prop where
  compact : IsCompact M
  nonempty : M.Nonempty
  pos : 0 ≤ H
  point : ∀ p ∈ M, ‖p.1‖ = 1
  normal : ∀ p ∈ M, ‖p.2‖ = 1
  orth : ∀ p ∈ M, ⟪p.1,p.2⟫ = 0
  curve : ∀ p ∈ M, ∀ v : E, ⟪p.1,v⟫ = 0 → ⟪p.2,v⟫ = 0 →
    ∃ (X N : ℝ → E) (w : E), X 0 = p.1 ∧ N 0 = p.2 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), (X s,N s) ∈ M) ∧
      HasDerivAt X v 0 ∧ HasDerivAt N w 0 ∧ -⟪w,v⟫ ≤ H * ‖v‖ ^ 2

/-- All closed hemispheres containing a set of directions. -/
def polar (K : Set E) : Set E := {m | ‖m‖ = 1 ∧ ∀ x ∈ K, 0 ≤ ⟪x,m⟫}

lemma le_one_inner {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ⟪x,y⟫ ≤ 1 := by
  simpa [hx, hy] using (le_abs_self _).trans (abs_real_inner_le_norm x y)

lemma inner_self_one {x : E} (hx : ‖x‖ = 1) : ⟪x,x⟫ = 1 := by
  simp [hx]

end AncientSphere
