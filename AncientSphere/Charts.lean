module

public import AncientSphere.PolarSpectrum
public import AncientSphere.GradientContinuity
public import AncientSphere.Classification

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

/-- The polar coordinates used for the backward limit and the reflected
flow both come from the same material solution. -/
theorem Embedded.charts [FiniteDimensional ℝ E] [CompactSpace X] [Nonempty X]
    (f : Embedded F K M P N k) (hd : 3 ≤ Module.finrank ℝ E) :
    Flow F K M P N k := by
  refine ⟨f.toMaterial,?_⟩
  intro e he L
  obtain ⟨c⟩ := f.graph_exists he L
  exact ⟨{
    r := c.r
    g := fun t x => ⨆ v : {v // direction e x v}, (grad (c.r t) x v.val)^2
    label := c.label
    rc := c.rc f he
    gc := c.gc f he hd
    kc := f.kc.comp (continuousOn_fst.prodMk (c.label_continuous f he))
      (fun p hp => ⟨hp.1.1,mem_univ _⟩)
    angle := c.angle
    graph := c.graph
    time := fun _ ht _ hx => c.time f he ht hx
    extension := by
      intro t ht x hx
      obtain ⟨R,hR,hr⟩ := c.local_extension f he ht hx
      exact ⟨R,hR.of_le (by simp),hr⟩
    spatial := fun _ ht _ hx => c.spatial f he ht hx
    grad_sq := fun _ _ _ _ => rfl
    principal := fun _ ht _ hx => c.principal f he ht hx
  }⟩

end AncientSphere

