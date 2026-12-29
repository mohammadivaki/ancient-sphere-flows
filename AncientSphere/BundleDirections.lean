module

public import AncientSphere.BundlePatch

/-!
# Compact space of material directions

Use finitely many closed coordinate balls and their unit directions.
Overlaps give repetitions of normal curvatures, and the same curvature
can be represented in any chart over the same base point.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n m : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}

abbrev Dir (n m : ℕ) :=
  Fin m × Metric.closedBall (0:D n) 1 × Metric.sphere (0:D n) 1

structure Cover (P N : ℝ → Y → E) (n m : ℕ) where
  center : Fin m → Y
  patch : ∀ i, Patch P N (center i) n
  covers : ∀ y, ∃ i z, z ∈ Metric.closedBall (0:D n) 1 ∧ (patch i).p z = y

theorem finite_cover [CompactSpace Y] (f : Family F K P N k) :
    ∃ m, Nonempty (Cover P N n m) := by
  let A (y) := (f.patches y).some
  let U := fun y => (A y).p '' Metric.ball 0 (1/2)
  obtain ⟨I,_,hI⟩ := isCompact_univ.elim_nhds_subcover U (fun y _ => (A y).covers)
  let e := (Fintype.equivFin I).symm
  refine ⟨_,⟨⟨fun i => (e i).val,fun i => A (e i).val,?_⟩⟩⟩
  intro y
  obtain ⟨v,hv,z,hz,hzy⟩ := mem_iUnion₂.mp (hI (mem_univ y))
  obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
  refine ⟨i,z,Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1)
    (Metric.ball_subset_closedBall hz),?_⟩
  rw [hi]
  exact hzy

theorem Frame.transfer [NeZero n] {J L J' L' : D n →L[ℝ] E} {d : Fin n → ℝ}
    (A : Frame J L d) (B : Frame J' L' d) {w : D n} (hw : w ≠ 0) :
    ∃ v : D n, ‖v‖ = 1 ∧ curvature J' L' v = curvature J L w := by
  let a := fun i => ⟪J w,J (A.u i)⟫
  let u := ∑ i, a i • B.u i
  have he (i) : ⟪J' u,J' (B.u i)⟫ = ⟪J w,J (A.u i)⟫ := by
    unfold u
    rw [real_inner_comm,map_sum]
    simp only [map_smul]
    exact B.ortho.inner_right_fintype a i
  have hs : ‖J' u‖^2 = ‖J w‖^2 := by rw [← B.sum_sq,← A.sum_sq]; simp only [he]
  have hi : J w ≠ 0 := fun h => hw (A.injective (h.trans (map_zero J).symm))
  have hu : u ≠ 0 := by
    intro hz
    simp [hz] at hs
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)) hs.symm
  have hp := norm_pos_iff.mpr hu
  refine ⟨‖u‖⁻¹ • u,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  rw [curvature_smul (inv_ne_zero hp.ne'),curvature,curvature,hs,A.numerator,B.numerator]
  simp only [he]

private theorem locally (j : Fin m) : ∀ᶠ i in 𝓝 j, i = j := by simp [nhds_discrete]

namespace Cover

variable (C : Cover P N n m)

def base (x : Dir n m) := (C.patch x.1).p x.2.1
def normal (t : ℝ) (x : Dir n m) := curvature
  (jacobian P (C.patch x.1).p t x.2.1) (jacobian N (C.patch x.1).p t x.2.1) x.2.2

variable [NeZero n] (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0)

omit [NeZero n] in
theorem base_continuous : Continuous C.base := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he : ∀ᶠ z : Dir n m in 𝓝 x, z.1 = x.1 :=
    continuous_fst.continuousAt.eventually (locally x.1)
  have hc : ContinuousAt (fun z : Dir n m => (C.patch x.1).p z.2.1) x :=
    ((C.patch x.1).continuous.continuousAt (Metric.isOpen_ball.mem_nhds
      (ball_large x.2.1.property))).comp (f := fun z : Dir n m => z.2.1.val) (by fun_prop)
  exact hc.congr (he.mono fun z hz => by unfold base; rw [hz])

include f hJ in
theorem represents (ht : t < 0) {J L : D n →L[ℝ] E}
    (A : Frame J L (k t y)) {w : D n} (hw : w ≠ 0) :
    ∃ x, C.base x = y ∧ C.normal t x = curvature J L w := by
  obtain ⟨i,z,hz,rfl⟩ := C.covers y
  obtain ⟨B,_⟩ := (C.patch i).principal f hJ ht (ball_large hz)
  obtain ⟨v,hv,hv'⟩ := A.transfer B hw
  exact ⟨⟨i,⟨z,hz⟩,⟨v,by simpa [Metric.mem_sphere] using hv⟩⟩,rfl,hv'⟩

include f hJ in
theorem principal (ht : t < 0) (y : Y) (j : Fin n) :
    ∃ x, C.base x = y ∧ C.normal t x = k t y j := by
  obtain ⟨i,z,hz,rfl⟩ := C.covers y
  obtain ⟨B,_⟩ := (C.patch i).principal f hJ ht (ball_large hz)
  obtain ⟨x,hx,h⟩ := C.represents f hJ ht B (B.nonzero j)
  exact ⟨x,hx,h.trans (B.value j)⟩

omit [NeZero n] in
theorem dir_ne_zero (x : Dir n m) : x.2.2.val ≠ 0 := by
  intro h
  have hh := Metric.mem_sphere.mp x.2.2.property
  simp [h] at hh

include f hJ in
theorem bounds (ht : t < 0) (x : Dir n m) :
    C.normal t x ∈ Icc 0 (∑ i, k t (C.base x) i) := by
  obtain ⟨A,_⟩ := (C.patch x.1).principal f hJ ht (ball_large x.2.1.property)
  refine A.bounds (dir_ne_zero x) ?_
  have hk := f.convex _ (show t ∈ Round.times (diag F) by rwa [hJ]) (C.base x)
  exact fun i => ⟨hk i,Finset.single_le_sum (f := k t (C.base x))
    (fun j _ => hk j) (Finset.mem_univ i)⟩


include f hJ in
theorem normal_continuous : ContinuousOn (fun p : ℝ × Dir n m => C.normal p.1 p.2)
    (Iio 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply ContinuousAt.continuousWithinAt
  change t < 0 at ht
  let A := C.patch x.1
  let z := x.2.1.val
  let w := x.2.2.val
  let g := fun p : ℝ × Dir n m => (p.1,p.2.2.1.val)
  let v := fun p : ℝ × Dir n m => spatial p.2.2.2.val
  let r (Z : ℝ → Y → E) := fun p => fderiv ℝ (pull A.p Z) (g p) (v p)
  have hc : Continuous g := by unfold g; fun_prop
  have hd : Continuous v := by unfold v spatial; fun_prop
  have hz : z ∈ Metric.ball 0 2 := ball_large x.2.1.property
  have hx := A.smoothX ht hz
  have hn := A.smoothN ht hz
  have hct (Z : ℝ → Y → E) (h : Variation.Smooth (pull A.p Z) (t,z)) :
      ContinuousAt (r Z) (t,x) :=
    (((h.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (f := g) hc.continuousAt).clm_apply hd.continuousAt)
  obtain ⟨W,_⟩ := A.principal f hJ ht hz
  have hp : r P (t,x) ≠ 0 := by
    change Variation.D (spatial w) (pull A.p P) (t,z) ≠ 0
    rw [← jacobian_eq hx.diff]
    exact fun h => dir_ne_zero x (W.injective (h.trans (map_zero _).symm))
  have hr := ((hct N hn).inner (hct P hx)).neg.div ((hct P hx).norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  apply hr.congr
  have he : ∀ᶠ p : ℝ × Dir n m in 𝓝 (t,x), p.2.1 = x.1 :=
    ((show Continuous (fun p : ℝ × Dir n m => p.2.1) by fun_prop).tendsto (t,x)).eventually
      (locally x.1)
  filter_upwards [he,(continuous_fst.tendsto (t,x)).eventually (gt_mem_nhds ht)] with p hi ht'
  have hz' := ball_large p.2.2.1.property
  unfold normal curvature
  rw [hi]
  rw [jacobian_eq (A.smoothX ht' hz').diff,jacobian_eq (A.smoothN ht' hz').diff]
  rfl

end Cover
end AncientSphere.Bundle

