module

public import AncientSphere.HeightUniform

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph
open Real
variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a b d B t y z : ℝ} {e x : E}
  {u : Solution F e a b} [FiniteDimensional ℝ E]

variable [NeZero n] {C : ℝ}

/-- The first height varies with the second height and the spatial jet fixed.
At the upper endpoint we differentiate from inside the curvature cone. -/
def Solution.heightDerivatives (u : Solution F e a b) (d : ℝ) : Set ℝ :=
  {v | ∃ t ∈ Icc a b, ∃ x ∈ equator e, ∃ z ∈ Icc d (u.r t x),
    v = derivWithin (u.phi t x) (Iic (u.r t x)) z}

/-- Equation (6.3). The supremum is over the entire cylinder. We can
decrease the lower cutoff for continuation past the initial interval. -/
theorem eq_6_3 (h : Speed F) (u : Solution F e a b)
    (hne : (Icc a b ×ˢ equator e).Nonempty) (hd : 0 < d) (hd' : d ≤ π/4) :
    ∃ Λ : ℝ, sSup (u.heightDerivatives d) < Λ ∧
      ∀ t ∈ Icc a b, ∀ x ∈ equator e,
        DifferentiableOn ℝ (u.phi t x) (Icc d (u.r t x)) ∧
        (d < u.r t x → ∀ y ∈ Icc d (u.r t x),
          derivWithin (u.phi t x) (Icc d (u.r t x)) y < Λ) := by
  obtain ⟨C,q⟩ := height_control u hne (half_pos hd) ((half_le_self hd.le).trans hd')
  obtain ⟨L,hL,hb⟩ := q.phi_bound h hne
  have hu : ∀ t ∈ Icc a b, ∀ x ∈ equator e, ∀ z ∈ Icc d (u.r t x),
      HasDerivWithinAt (u.phi t x) (derivWithin (u.phi t x) (Icc (d/2) (u.r t x)) z)
        (Iic (u.r t x)) z ∧ derivWithin (u.phi t x) (Icc (d/2) (u.r t x)) z ≤ L := by
    intro t ht x hx z hz
    have hz' := (half_lt_self hd).trans_le hz.1
    have hs : z ∈ Icc (d/2) (u.r t x) := ⟨hz'.le,hz.2⟩
    have hf := q.differentiable ht hx h z hs
    exact ⟨hf.hasDerivWithinAt.mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hz')) self_mem_nhdsWithin),
      height_deriv_le (hb _ ht _ hx) (hz'.trans_le hz.2) hs hf⟩

  have hlt : L < L+1 := by linarith
  refine ⟨L+1,lt_of_le_of_lt (Real.sSup_le ?_ hL) hlt,?_⟩
  · rintro _ ⟨t,ht,x,hx,z,hz,rfl⟩
    obtain ⟨hf,hle⟩ := hu t ht x hx z hz
    rw [hf.derivWithin (uniqueDiffOn_Iic _ _ hz.2)]
    exact hle
  · intro t ht x hx
    refine ⟨(q.differentiable ht hx h).mono (Icc_subset_Icc (half_le_self hd.le) le_rfl),?_⟩
    intro hdu y hy
    obtain ⟨hf,hle⟩ := hu t ht x hx y hy
    rw [(hf.mono Icc_subset_Iic_self).derivWithin (uniqueDiffOn_Icc hdu y hy)]
    exact hle.trans_lt hlt

/-- The choice of λ with the lower endpoint π/4 on p. 72. -/
theorem eq_6_3_Q (h : Speed F) (u : Solution F e a b)
    (hne : (Icc a b ×ˢ equator e).Nonempty) :
    ∃ Λ : ℝ, sSup (u.heightDerivatives (π/4)) < Λ ∧
      ∀ t ∈ Icc a b, ∀ x ∈ equator e,
        DifferentiableOn ℝ (u.phi t x) (Icc (π/4) (u.r t x)) ∧
        (π/4 < u.r t x → ∀ y ∈ Icc (π/4) (u.r t x),
          derivWithin (u.phi t x) (Icc (π/4) (u.r t x)) y < Λ) :=
  eq_6_3 h u hne (by positivity) le_rfl

end Graph
end AncientSphere
