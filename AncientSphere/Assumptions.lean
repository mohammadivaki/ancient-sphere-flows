module

public import AncientSphere.Speed

/-!
# Assumption 1.1

The coordinate derivatives are required to be nonnegative only in the open
positive cone. On the boundary we use continuity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace AncientSphere

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ}

/-- Assumption 1.1 with the partial derivatives in (iii) evaluated on the
coordinate vectors. A speed is represented by a symmetric extension to ℝⁿ. -/
structure Assumption_1_1 (F : (Fin n → ℝ) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ F {k | ∀ i, 0 < k i}
  cont : ContinuousOn F (Ici 0)
  symmetric : ∀ (k : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), F (k ∘ σ) = F k
  pos : ∀ k, (∀ i, 0 < k i) → 0 < F k
  zero : F 0 = 0
  partial_nonneg : ∀ k, (∀ i, 0 < k i) → ∀ i, 0 ≤ fderiv ℝ F k (Pi.single i 1)

namespace Assumption_1_1

variable {x y : Fin n → ℝ}

private lemma open_positive : IsOpen {k : Fin n → ℝ | ∀ i, 0 < k i} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The differential is nonnegative in every nonnegative direction. -/
lemma differential_nonneg (h : Assumption_1_1 F) (hx : ∀ i, 0 < x i) (hy : 0 ≤ y) :
    0 ≤ fderiv ℝ F x y := by
  have he : y = ∑ i, y i • (Pi.single i 1 : Fin n → ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (hy i) (h.partial_nonneg x hx i)

/-- Apply (iii) on the segment from x to y in the open positive cone. -/
lemma segment_le (h : Assumption_1_1 F) (hx : ∀ i, 0 < x i) (hxy : x ≤ y) : F x ≤ F y := by
  let c : ℝ → Fin n → ℝ := fun t => x + t • (y - x)
  have hy : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) : 0 < c t i :=
    add_pos_of_pos_of_nonneg (hx i) (mul_nonneg ht.1 (hy i))
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F ∘ c) (fderiv ℝ F (c t) (y - x)) t := by
    have hF := (h.smooth.contDiffAt (open_positive.mem_nhds (hc t ht))).differentiableAt
      (by simp)
    apply hF.hasFDerivAt.comp_hasDerivAt
    simpa [c] using (((hasDerivAt_id t).smul_const (y-x)).const_add x)
  have hm : MonotoneOn (F ∘ c) (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (f' := fun t => fderiv ℝ F (c t) (y - x))
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => h.differential_nonneg (hc t (interior_subset ht)) hy)
  simpa [c] using hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

private lemma tendsto_shift (h : ContinuousOn F (Ici 0)) (hx : 0 ≤ x) :
    Tendsto (fun ε : ℝ => F (fun i => x i + ε)) (𝓝[>] 0) (𝓝 (F x)) := by
  apply (h x hx).tendsto.comp (f := fun ε : ℝ => fun i => x i + ε)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun ε : ℝ => fun i => x i + ε) := by fun_prop
    simpa using hc.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fun i => add_nonneg (hx i) (le_of_lt hε)

/-- The order inequality extends to both endpoints of any segment in the
closed cone by first adding ε to every principal curvature. -/
theorem monotone (h : Assumption_1_1 F) : MonotoneOn F (Ici 0) := by
  intro x hx y hy hxy
  apply le_of_tendsto_of_tendsto (tendsto_shift h.cont hx) (tendsto_shift h.cont hy)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h.segment_le (x := fun i => x i + ε) (y := fun i => y i + ε)
    (fun i => add_pos_of_nonneg_of_pos (hx i) hε) (fun i => add_le_add_left (hxy i) _)

theorem speed (h : Assumption_1_1 F) : Speed F :=
  ⟨h.symmetric,h.zero,h.pos,h.monotone,h.cont,h.smooth⟩

/-- Any speed given only on the closed positive cone has a symmetric
representative on ℝⁿ. No condition on the values of F outside the cone is
needed. Symmetry on the boundary follows from symmetry in the interior. -/
theorem symmetric_extension
    (hs : ContDiffOn ℝ ∞ F {k | ∀ i, 0 < k i}) (hc : ContinuousOn F (Ici 0))
    (hsym : ∀ k, (∀ i, 0 < k i) → ∀ σ : Equiv.Perm (Fin n), F (k ∘ σ) = F k)
    (hp : ∀ k, (∀ i, 0 < k i) → 0 < F k) (hz : F 0 = 0)
    (hd : ∀ k, (∀ i, 0 < k i) → ∀ i, 0 ≤ fderiv ℝ F k (Pi.single i 1)) :
    ∃ G, EqOn G F (Ici 0) ∧ Assumption_1_1 G := by
  classical
  let G := fun k => if 0 ≤ k then F k else 0
  have he : EqOn G F (Ici 0) := fun _ h => ite_eq_left h
  have hi : EqOn G F {k | ∀ i, 0 < k i} := fun _ h => he (fun i => (h i).le)
  refine ⟨G,he,hs.congr hi,hc.congr he,?_,?_,(he self_mem_Ici).trans hz,?_⟩
  · intro k σ
    by_cases hk : 0 ≤ k
    · have hσ : 0 ≤ k ∘ σ := fun i => hk (σ i)
      rw [he hk,he hσ]
      apply tendsto_nhds_unique (tendsto_shift hc hσ)
      apply (tendsto_shift hc hk).congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hsym (fun i => k i + ε) (fun i => add_pos_of_nonneg_of_pos (hk i) hε) σ).symm
    · have hσ : ¬ 0 ≤ k ∘ σ := by
        intro h
        apply hk
        intro i
        simpa using h (σ.symm i)
      simp [G,hσ,hk]
  · intro k hk
    rw [hi hk]
    exact hp _ hk
  · intro k hk i
    have h : G =ᶠ[𝓝 k] F := by
      filter_upwards [open_positive.mem_nhds hk] with z hz
      exact hi hz
    rw [h.fderiv_eq]
    exact hd _ hk i

end Assumption_1_1
end AncientSphere
