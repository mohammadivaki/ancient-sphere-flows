module

public import AncientSphere.SmoothConvex

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


open AncientSphere.Bundle Real

variable [FiniteDimensional ℝ E] {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    {J : Set ℝ} {K : ℝ → Set E} {P N : ℝ → X → E} {F : (Fin n → ℝ) → ℝ}

/-- The interval in Lemma 3.2 is arbitrary. In particular its inclusion
in the lifespan of the shrinking spheres is a conclusion. -/
structure ConvexFamilyOn (J : Set ℝ) (K : ℝ → Set E) (P N : ℝ → X → E) (n : ℕ) : Prop where
  dimension : Module.finrank ℝ E = n+2
  time : IsOpen J
  slices : ∀ t ∈ J, ConvexSlice (K t) (P t) (N t)
  charts : ∀ y, Nonempty (LocalChart J P N y n)

namespace ConvexFamilyOn

variable (f : ConvexFamilyOn J K P N n)

def κ : ℝ → X → Fin n → ℝ := (LocalChart.principal_data f.dimension f.time f.charts
  (fun t ht i => ((f.slices t ht).point i).2) (fun t ht => (f.slices t ht).unit)
  (fun t ht => (f.slices t ht).tangent)).choose

theorem principal : PrincipalCoordinates J P N f.κ :=
  (LocalChart.principal_data f.dimension f.time f.charts
    (fun t ht i => ((f.slices t ht).point i).2) (fun t ht => (f.slices t ht).unit)
    (fun t ht => (f.slices t ht).tangent)).choose_spec.1

theorem geometry (hF : Assumption_1_1 F)
    (hm : ∀ t ∈ J, ∀ z, HasDerivAt (fun s => P s z) (F (f.κ t z) • N t z) t) :
    OuterGeometry F (normalGraph P N) P N f.κ J := by
  have hp (t) (ht : t ∈ J) (i) := ((f.slices t ht).point i).2
  have ho (t) (ht : t ∈ J) := (f.slices t ht).tangent
  have hs (t) (ht : t ∈ J) (i j) : 0 ≤ ⟪P t i,N t j⟫ :=
    ((f.slices t ht).supports (f.principal.tangentCurves ht) j).2 _
      ((f.slices t ht).closed.frontier_subset ((f.slices t ht).point i).1)
  have he (t) (_ : t ∈ J) : normalGraph P N t = range fun i => (P t i,N t i) := rfl
  exact (f.principal.tangents he hp hs ho).outerGeometry hF.speed
    (material_continuity f.time f.charts).1 he hp (fun t ht => (f.slices t ht).unit) ho
    (fun t ht => f.principal.curvature_nonneg ht (f.slices t ht)) hm

end ConvexFamilyOn

/-- Lemma 3.2 for smooth convex slices. The comparison with a strictly
smaller spherical cap gives the lifespan bound by avoidance. -/
theorem lemma_3_2_smooth [CompactSpace X] [Nonempty X]
    (hF : Assumption_1_1 F) (f : ConvexFamilyOn J K P N n)
    (hm : ∀ t ∈ J, ∀ z, HasDerivAt (fun s => P s z) (F (f.κ t z) • N t z) t)
    (hJ : J ⊆ Iio 0) (hInt : ∀ t ∈ J, Ico t 0 ⊆ J)
    (hne : ∀ t ∈ J, ∀ e : E, ‖e‖ = 1 → K t ≠ {z : E | 0 ≤ ⟪z,e⟫}) :
    J ⊆ Round.times (diag F) :=
  (f.geometry hF hm).lemma_3_2 hJ hInt
    (fun t ht => (f.slices t ht).body (f.principal.tangentCurves ht)) hne

end AncientSphere
