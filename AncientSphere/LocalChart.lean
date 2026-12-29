module

public import AncientSphere.BundlePatch

/-!
# Local material coordinates of a smooth immersion

The spatial differential is injective, and the prescribed sphere normal
is orthogonal to its range. No principal directions are assumed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {P N : ℝ → Y → E} {t : ℝ} {z : D n} {y : Y} {J : Set ℝ}

structure LocalChart (J : Set ℝ) (P N : ℝ → Y → E) (y : Y) (n : ℕ) where
  p : OpenPartialHomeomorph (D n) Y
  zero : 0 ∈ p.source
  center : p 0 = y
  position : ContDiffOn ℝ ∞ (pull p P) (J ×ˢ p.source)
  normal : ContDiffOn ℝ ∞ (pull p N) (J ×ˢ p.source)
  regular : ∀ t ∈ J, ∀ z ∈ p.source, Function.Injective (jacobian P p t z)
  tangent : ∀ t ∈ J, ∀ z ∈ p.source, ∀ w, ⟪N t (p z),jacobian P p t z w⟫ = 0

namespace LocalChart

variable (A : LocalChart J P N y n) (hJ : IsOpen J)

theorem mem_target : y ∈ A.p.target := by
  simpa only [A.center] using A.p.map_source A.zero

theorem symm_center : A.p.symm y = 0 := by
  simpa only [A.center] using A.p.left_inv A.zero

include hJ

theorem smoothX (ht : t ∈ J) (hz : z ∈ A.p.source) :
    Variation.Smooth (pull A.p P) (t,z) := by
  have ho := hJ.prod A.p.open_source
  filter_upwards [ho.mem_nhds (show (t,z) ∈ _ from ⟨ht,hz⟩)] with q hq
  exact A.position.contDiffAt (ho.mem_nhds hq)

theorem smoothN (ht : t ∈ J) (hz : z ∈ A.p.source) :
    Variation.Smooth (pull A.p N) (t,z) := by
  have ho := hJ.prod A.p.open_source
  filter_upwards [ho.mem_nhds (show (t,z) ∈ _ from ⟨ht,hz⟩)] with q hq
  exact A.normal.contDiffAt (ho.mem_nhds hq)

theorem sliceX (ht : t ∈ J) (hz : z ∈ A.p.source) :
    ContDiffAt ℝ ∞ (P t ∘ A.p) z :=
  (A.smoothX hJ ht hz).self_of_nhds.comp (f := fun q => (t,q)) z (by fun_prop)

theorem sliceN (ht : t ∈ J) (hz : z ∈ A.p.source) :
    ContDiffAt ℝ ∞ (N t ∘ A.p) z :=
  (A.smoothN hJ ht hz).self_of_nhds.comp (f := fun q => (t,q)) z (by fun_prop)

end LocalChart
end AncientSphere.Bundle
