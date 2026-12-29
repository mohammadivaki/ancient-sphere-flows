module

public import AncientSphere.Assumptions
public import AncientSphere.SpectralConvexity

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Variation

/-- For either type of speed in Theorem 4.1, strict monotonicity in the
order sense gives strict ellipticity on the open positive cone. -/
theorem Assumption_1_1.increasing {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (h : Assumption_1_1 F) (hm : StrictMonoOn F {k | ∀ i, 0 < k i})
    (hc : ConvexOn ℝ {k | ∀ i, 0 < k i} F ∨ ConcaveOn ℝ {k | ∀ i, 0 < k i} F)
    (k : Fin n → ℝ) (hk : ∀ i, 0 < k i) : IncreasingAt F k := by
  intro i
  let v : Fin n → ℝ := Pi.single i 1
  let L : ℝ →ᵃ[ℝ] (Fin n → ℝ) := AffineMap.lineMap k (v + k)
  let U := {x : Fin n → ℝ | ∀ j, 0 < x j}
  have ho : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have he : ⇑L = fun s => k + s • v := by
    ext s
    rw [show L = _ from rfl, AffineMap.lineMap_apply_module',add_sub_cancel_right,add_comm]
  have h0 : L 0 = k := by simp [he]
  have hL : Continuous L := by rw [he]; fun_prop
  have hd : DifferentiableAt ℝ (F ∘ L) 0 :=
    (h.smooth.contDiffAt (ho.mem_nhds (show L 0 ∈ U by rwa [h0]))).differentiableAt
      (by simp) |>.comp _ (by rw [he]; fun_prop)
  have h₀ : (0:ℝ) ∈ L ⁻¹' U := by change L 0 ∈ U; rw [h0]; exact hk
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hL).mem_nhds h₀)
  have hmono : StrictMono L := by
    intro x y hxy
    apply lt_of_le_not_ge
    · intro j
      by_cases hj : j = i
      · simpa [he,hj,v] using hxy.le
      · simp [he,v,hj]
    · intro h'
      have := h' i
      simp [he,v] at this
      exact hxy.not_ge this
  change 0 < deriv (fun s => F (k + s • v)) 0
  rw [show (fun s => F (k + s • v)) = F ∘ L by rw [he]; rfl]
  rcases hc with hconv|hconc
  · have h₁ : -(a/2) < 0 := by linarith
    have hu : -(a/2) ∈ L ⁻¹' U := hs (by simp [abs_of_pos ha,half_lt_self ha])
    refine lt_of_lt_of_le ?_ ((hconv.comp_affineMap L).slope_le_deriv hu h₀ h₁ hd)
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr (hm hu h₀ (hmono h₁))) (sub_pos.mpr h₁)
  · have h₁ := half_pos ha
    have hu : a/2 ∈ L ⁻¹' U := hs (by simp [abs_of_pos ha,half_lt_self ha])
    refine lt_of_lt_of_le ?_ ((hconc.comp_affineMap L).slope_le_deriv h₀ hu h₁ hd)
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr (hm h₀ hu (hmono h₁))) (sub_pos.mpr h₁)

end AncientSphere
