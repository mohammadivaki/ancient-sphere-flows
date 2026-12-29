import AncientSphere.HarnackSphere
import AncientSphere.Flow
import AncientSphere.SphericalSolution
import AncientSphere.Assumptions

/-!
# The backward mean curvature bound in Theorem 1.2

In the homogeneous case the interval of Lemma 3.1(ii) is the ancient time
interval. Proposition 3.4 then gives the curvature hypothesis of Theorem 1.2.
-/

open Filter Set TauCeti TauCeti.Manifold HarnackFlows
open scoped ContDiff Manifold

noncomputable section

namespace AncientSphere

/-- Assumption 1.1 with the strict ellipticity and homogeneity of Proposition 3.4. -/
def Assumption_1_1.principal {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : Assumption_1_1 F)
    (hm : ∀ k, (∀ i, 0 < k i) → ∀ i, 0 < fderiv ℝ F k (Pi.single i 1))
    (hh : ∀ k, (∀ i, 0 < k i) → ∀ r : ℝ, 0 < r → F (r • k) = r * F k) :
    PrincipalSpeed n where
  Φ := F
  smooth := h.smooth
  symmetric := fun k _ => h.symmetric k
  pos := h.pos
  mono := hm
  hom := hh

namespace Harnack.SphereFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] [Nonempty M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [NeZero n] {F : PrincipalSpeed n} (D : SphereFlow I M V F)

/-- Proposition 3.4 gives the precise boundedness hypothesis used in §5. -/
theorem boundedPast (h : Speed F.Φ) (hF : ConvexOn ℝ (posCone n) F.Φ) :
    BoundedPast F.Φ (fun t y => D.κ (y,t)) := by
  obtain ⟨z,hz⟩ := (D.proposition_3_4 hF).2 1 one_pos
  have ht : (-1 : ℝ) ∈ Round.times (diag F.Φ) := by
    rw [(lemma_3_1_ii h F.hom).1]
    norm_num
  exact ⟨-1,ht,_,fun t _ hle y => hz y t hle⟩

end Harnack.SphereFlow
end AncientSphere
