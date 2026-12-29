module

public import AncientSphere.BundleChart
public import AncientSphere.BundleScale

/-!
# Remark 4.3 for a convex ancient solution in material coordinates
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}
    [FiniteDimensional ℝ E] [NeZero n] {A : Patch P N y n}


open Pinching TimeChange

variable [CompactSpace Y] [ConnectedSpace Y]

theorem Family.remark_normalized (f : Family F K P N k) (hn : 2 ≤ n)
    (hF : Speed F) (H : NormalizedSpeed 1 F)
    (hc : ContDiffOn ℝ 1 F (Ici 0))
    (hneq : ∃ t < 0, ¬ ∃ e : E, ‖e‖ = 1 ∧ range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}) :
    (∀ t < 0, ∀ y i, 0 < k t y i) ∧
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  have hJ := (lemma_3_1_ii hF H.homogeneous).1
  obtain ⟨m,⟨C⟩⟩ := finite_cover f
  have hg (s : ℝ) (hs : s < 0) : s ∈ Round.times (diag F) := by rwa [hJ]
  refine remark_4_3_family (V := V n) (B := D n) (E := E) (P := P) (N := N)
    (κ := k) (base := C.base) (r := C.normal) hn H hF.zero hc
    (fun s hs => f.convex _ (hg s hs)) (hJ ▸ f.kc)
    (f.chart hJ) (fun _ hs => f.principalCharts hJ hs) (fun _ hs => f.boundary hJ hs)
    hneq C.base_continuous (fun _ h x => (C.bounds f hJ h x).1)
    (fun _ h x => (C.bounds f hJ h x).2) (C.normal_continuous f hJ)
    (fun _ h => C.principal f hJ h) ?_ (fun _ h => f.normal_time _ (hg _ h))
    (fun _ h => f.motion _ (hg _ h))
  intro t ht x hx
  obtain ⟨R,_⟩ := C.jet f hJ ht x one_ne_zero (fun b hb => by simpa using hx b hb)
  exact ⟨R⟩

/-- Remark 4.3. We normalize time as in Theorem 4.1. The proof on the
closed cone uses the speed equation and the strong maximum principle
before applying the pinching argument. -/
theorem Family.remark_4_3 (f : Family F K P N k) (hn : 2 ≤ n)
    (hF : Speed F)
    (hhom : ∀ d, (∀ i, 0 < d i) → ∀ r : ℝ, 0 < r → F (r • d) = r * F d)
    (hconv : ConvexOn ℝ {d | ∀ i, 0 < d i} F)
    (hc : ContDiffOn ℝ 1 F (Ici 0))
    (hneq : ∃ t < 0, ¬ ∃ e : E, ‖e‖ = 1 ∧ range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}) :
    (∀ t < 0, ∀ y i, 0 < k t y i) ∧
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  obtain ⟨a,ha,H⟩ := normalized hF (Or.inl rfl) hhom (by simpa using hconv)
  have hG := scaled_speed hF ha
  have hJ := (lemma_3_1_ii hF hhom).1
  have hJ' := (lemma_3_1_ii hG H.homogeneous).1
  have neg (s : ℝ) (hs : s < 0) : s/a < 0 := div_neg_of_neg_of_pos hs ha
  obtain ⟨u,hu,hu'⟩ := hneq
  obtain ⟨hpos,e,he,b,hb,hsph⟩ :=
    (f.scaled ha hJ hJ').remark_normalized hn hG H (contDiffOn_const.mul hc)
      ⟨u/a,neg u hu,by simpa only [atTime,mul_div_cancel₀ _ ha.ne'] using hu'⟩
  refine ⟨?_,e,he,fun s => b (s/a),?_,?_⟩
  · intro s hs
    simpa only [atTime,mul_div_cancel₀ _ ha.ne'] using hpos _ (neg s hs)
  · intro s hs t ht hst
    exact hb (neg _ hs) (neg _ ht) ((div_lt_div_iff_of_pos_right ha).mpr hst)
  · intro s hs
    simpa only [atTime,mul_div_cancel₀ _ ha.ne'] using hsph _ (neg s hs)

end AncientSphere.Bundle
