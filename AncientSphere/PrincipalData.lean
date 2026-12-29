module

public import AncientSphere.ChartPrincipal
public import AncientSphere.FrameContinuity

/-!
# Continuity of the ordered principal curvatures

The chartwise generalized eigenvalue problem determines the same
ordered curvatures on overlapping charts. Neither smooth principal
directions nor distinct eigenvalues are required.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle.LocalChart

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {P N : ℝ → Y → E} {t : ℝ} {z : D n} {y : Y} {J : Set ℝ}

theorem jacobian_continuous (A : LocalChart J P N y n) (hJ : IsOpen J)
    {Z : ℝ → Y → E} (hZ : ContDiffOn ℝ ∞ (pull A.p Z) (J ×ˢ A.p.source)) :
    ContinuousOn (fun q : V n => jacobian Z A.p q.1 q.2) (J ×ˢ A.p.source) := by
  let L := ContinuousLinearMap.inr ℝ ℝ (D n)
  have he (q : V n) (hq : q ∈ J ×ˢ A.p.source) :
      jacobian Z A.p q.1 q.2 = (fderiv ℝ (pull A.p Z) q).comp L := by
    exact ContinuousLinearMap.ext fun w => jacobian_eq
      ((hZ.contDiffAt ((hJ.prod A.p.open_source).mem_nhds hq)).differentiableAt (by simp)) w
  apply ContinuousOn.congr _ he
  intro q hq
  have hh := hZ.contDiffAt ((hJ.prod A.p.open_source).mem_nhds hq)
  exact ((hh.fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp
    (continuousAt_const (y := L))).continuousWithinAt

variable [FiniteDimensional ℝ E] [NeZero n]

theorem indexed_unique (A : LocalChart J P N y n) (hJ : IsOpen J)
    (ht : t ∈ J) (hp : ∀ x, ‖P t x‖ = 1) {k k' : Fin n → ℝ}
    (h : Indexed (P t) (N t) y k) (h' : Indexed (P t) (N t) y k')
    (hk : Monotone k) (hk' : Monotone k') : k = k' := by
  obtain ⟨B⟩ := A.indexed_frame hJ ht A.zero hp (k := k) (by rwa [A.center])
  obtain ⟨B'⟩ := A.indexed_frame hJ ht A.zero hp (k := k') (by rwa [A.center])
  funext i
  obtain ⟨_,_,hl,hr⟩ := B.crossing B' hk hk' i
  obtain ⟨_,_,hl',hr'⟩ := B'.crossing B hk' hk i
  exact le_antisymm (hl.trans hr) (hl'.trans hr')

theorem indexed_continuous (hJ : IsOpen J)
    (c : ∀ y : Y, Nonempty (LocalChart J P N y n))
    (hp : ∀ t ∈ J, ∀ x, ‖P t x‖ = 1) {k : ℝ → Y → Fin n → ℝ}
    (hk : ∀ t ∈ J, ∀ x, Monotone (k t x))
    (hi : ∀ t ∈ J, ∀ x, Indexed (P t) (N t) x (k t x)) :
    ContinuousOn (Function.uncurry k) (J ×ˢ univ) := by
  rintro ⟨t,y⟩ hty
  obtain ⟨A⟩ := c y
  have hc : ContinuousOn (fun q : V n => k q.1 (A.p q.2)) (J ×ˢ A.p.source) :=
    continuous_curvatures (A.jacobian_continuous hJ A.position)
      (A.jacobian_continuous hJ A.normal)
      (fun q hq => A.regular _ hq.1 _ hq.2)
      (fun q hq => A.indexed_frame hJ hq.1 hq.2 (hp _ hq.1) (hi _ hq.1 _))
      (fun q hq => hk _ hq.1 _)
  let g : ℝ × Y → V n := fun q => (q.1,A.p.symm q.2)
  have hg : ContinuousOn g (J ×ˢ A.p.target) :=
    continuousOn_fst.prodMk (A.p.symm.continuousOn.comp continuousOn_snd fun _ hq => hq.2)
  have h : ContinuousOn (Function.uncurry k) (J ×ˢ A.p.target) := by
    refine (hc.comp hg fun _ hq => ⟨hq.1,A.p.map_target hq.2⟩).congr ?_
    intro q hq
    change k q.1 q.2 = k q.1 (A.p (A.p.symm q.2))
    rw [A.p.right_inv hq.2]
  exact (h.continuousAt ((hJ.prod A.p.open_target).mem_nhds
    (show (t,y) ∈ _ from ⟨hty.1,A.mem_target⟩))).continuousWithinAt

theorem ordered_data (dim : Module.finrank ℝ E = n+2) (hJ : IsOpen J)
    (c : ∀ y : Y, Nonempty (LocalChart J P N y n))
    (hp : ∀ t ∈ J, ∀ x, ‖P t x‖ = 1) (hm : ∀ t ∈ J, ∀ x, ‖N t x‖ = 1)
    (ho : ∀ t ∈ J, ∀ x, ⟪P t x,N t x⟫ = 0) :
    ∃ k : ℝ → Y → Fin n → ℝ, (∀ t ∈ J, ∀ x, Indexed (P t) (N t) x (k t x)) ∧
      (∀ t ∈ J, ∀ x, Monotone (k t x)) ∧ ContinuousOn (Function.uncurry k) (J ×ˢ univ) := by
  have he (t : ℝ) (x : Y) : ∃ k : Fin n → ℝ, t ∈ J →
      Monotone k ∧ Indexed (P t) (N t) x k := by
    by_cases ht : t ∈ J
    · obtain ⟨A⟩ := c x
      obtain ⟨k,hk⟩ := A.indexed_exists hJ dim ht (hp _ ht) (hm _ ht) (ho _ ht)
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose k hk using he
  have hm' : ∀ t ∈ J, ∀ x, Monotone (k t x) := fun t ht x => (hk t x ht).1
  have hi : ∀ t ∈ J, ∀ x, Indexed (P t) (N t) x (k t x) := fun t ht x => (hk t x ht).2
  exact ⟨k,hi,hm',indexed_continuous hJ c hp hm' hi⟩

/-- Smooth local immersions in the sphere with smooth sphere normals
have principal coordinates and continuous ordered principal curvatures. -/
theorem principal_data (dim : Module.finrank ℝ E = n+2) (hJ : IsOpen J)
    (c : ∀ y : Y, Nonempty (LocalChart J P N y n))
    (hp : ∀ t ∈ J, ∀ x, ‖P t x‖ = 1) (hm : ∀ t ∈ J, ∀ x, ‖N t x‖ = 1)
    (ho : ∀ t ∈ J, ∀ x, ⟪P t x,N t x⟫ = 0) :
    ∃ k : ℝ → Y → Fin n → ℝ, PrincipalCoordinates J P N k ∧
      (∀ t ∈ J, ∀ x, Monotone (k t x)) ∧ ContinuousOn (Function.uncurry k) (J ×ˢ univ) := by
  obtain ⟨k,hi,hk,hc⟩ := ordered_data dim hJ c hp hm ho
  refine ⟨k,?_,hk,hc⟩
  intro t ht x
  obtain ⟨ψ,U,_,h⟩ := hi t ht x
  exact ⟨ψ,U,h⟩

end AncientSphere.Bundle.LocalChart
