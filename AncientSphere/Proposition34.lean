import AncientSphere.HarnackClassification

open TauCeti TauCeti.Manifold HarnackFlows Function Set VectorField
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace AncientSphere
open AncientSphere.Bundle AncientSphere.Harnack

/-- Proposition 3.4. In the orthonormal principal basis of the immersion,
the inverse second fundamental form has diagonal entries 1/κᵢ. -/
theorem proposition_3_4_smooth {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (D n) M] [T2Space M] [IsManifold 𝓘(ℝ,D n) ∞ M] [CompactSpace M] [Nonempty M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : StrictImmersion (n := n) M V) {f : (Fin n → ℝ) → ℝ}
    (hs : Assumption_1_1 f) (hm : StrictMonoOn f (posCone n))
    (hh : ∀ k ∈ posCone n, ∀ r : ℝ, 0 < r → f (r • k) = r * f k)
    (hf : ConvexOn ℝ (posCone n) f)
    (motion : ∀ t < 0, ∀ y : M, HasDerivAt (fun s => S.P s y) (f (S.k t y) • S.N t y) t) :
    (∀ y : M, ∀ t : ℝ, ∀ ht : t < 0,
      0 ≤ deriv (fun s => f (S.k s y)) t -
        ∑ i, (mvfderiv 𝓘(ℝ,D n) (fun z => f (S.k t z)) y
          ((S.frame t ht y).choose i)) ^ 2 / S.k t y i) ∧
    ∀ t₀ : ℝ, 0 < t₀ → ∃ z : M, ∀ y : M, ∀ t ≤ -t₀,
      (∑ i, S.k t y i) ≤ (n : ℝ) / f 1 * f (S.k (-t₀) z) := by
  let F := hs.principal (hs.partial_pos hm hf) hh
  have he : S.Evolves F := S.velocity_iff.mpr motion
  obtain ⟨hd,hb⟩ := S.proposition_3_4 he hf
  refine ⟨fun y t ht => ?_,hb⟩
  have h := hd y t ht
  rw [SphereFlow.gradientTerm, dite_eq_left ht] at h
  exact h

end AncientSphere
