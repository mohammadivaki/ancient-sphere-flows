module

public import AncientSphere.BundleSite

/-!
# Principal curvatures near the centre of normal coordinates

Changing coordinates transforms both fundamental forms by congruence.
Their generalized eigenvalues are the original principal curvatures.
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

open Variation (Forms D2 Smooth)
open Variation.Spectrum (shape Mat)
open TraceExtension (metric Principal)
open scoped Matrix

omit [FiniteDimensional ℝ E] [NeZero n] in
theorem principal_of_basis {d : Fin n → ℝ} {M : Forms n}
    {J L : D n →L[ℝ] E} (B : Frame J L d)
    (b : Module.Basis (Fin n) ℝ (D n)) (R : D n →L[ℝ] D n) (hR : R.IsInvertible)
    (hg : ∀ i j, metric M i j = ⟪J (R (b i)),J (R (b j))⟫)
    (hh : ∀ i j, shape M i j = -⟪L (R (b j)),J (R (b i))⟫) :
    Principal M d := by
  let Q : Mat n := b.toMatrix (fun j => R.inverse (B.u j))
  have hs (j) : ∑ i, Q i j • R (b i) = B.u j := by
    have h := congrArg R (b.sum_repr (R.inverse (B.u j)))
    rw [map_sum,hR.self_apply_inverse] at h
    simpa only [map_smul,Q,Module.Basis.toMatrix_apply] using h
  have hJ (j) : ∑ i, Q i j • J (R (b i)) = J (B.u j) :=
    by simpa only [map_sum,map_smul] using congrArg J (hs j)
  have hL (j) : ∑ i, Q i j • L (R (b i)) = L (B.u j) :=
    by simpa only [map_sum,map_smul] using congrArg L (hs j)
  have hm (i j) : (metric M * Q) i j = ⟪J (R (b i)),J (B.u j)⟫ := by
    rw [Matrix.mul_apply,← hJ j,inner_sum]
    simp only [hg,real_inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hid : Qᵀ * (metric M * Q) = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.transpose_apply,hm,← real_inner_smul_left,← sum_inner,hJ]
    by_cases h : i = j
    · subst j
      simp [B.unit]
    simp only [h,↓reduceIte]
    exact B.ortho.2 h
  have hd := Matrix.isUnit_det_of_left_inverse hid
  rw [Matrix.det_mul,isUnit_iff_ne_zero,mul_ne_zero_iff,
    ← isUnit_iff_ne_zero,← isUnit_iff_ne_zero] at hd
  obtain ⟨hg',hq⟩ := hd
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hg',Q,(Matrix.isUnit_iff_isUnit_det _).mpr hq,?_⟩
  ext i j
  rw [Matrix.mul_diagonal,hm,Matrix.mul_apply]
  have he := congrArg (fun w : E => -⟪w,J (R (b i))⟫) (hL j)
  simp only [sum_inner,real_inner_smul_left,← Finset.sum_neg_distrib,B.eigen] at he
  simp only [hh]
  rw [real_inner_comm (J (R (b i))) (J (B.u j))] at he
  simp only [neg_mul,neg_neg] at he
  rw [mul_comm,← he]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Site
variable (S : Site F K k A t z)

def W := Variation.forms S.Q.X S.Q.M S.v

omit [NeZero n] in
theorem near_coordinates : ∀ᶠ u in 𝓝 (t,(0:D n)), u.1 < 0 ∧
    S.Q.b u.2 ∈ Metric.ball 0 2 ∧ DifferentiableAt ℝ S.Q.b u.2 ∧
    (fderiv ℝ S.Q.b u.2).IsInvertible ∧
    ∀ w : D n, Variation.D (spatial w) S.Q.X u =
        jacobian P A.p u.1 (S.Q.b u.2) (fderiv ℝ S.Q.b u.2 w) ∧
      Variation.D (spatial w) S.Q.M u =
        jacobian N A.p u.1 (S.Q.b u.2) (fderiv ℝ S.Q.b u.2 w) := by
  have hi : (fderiv ℝ S.Q.b 0).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ _,S.Q.derivative.symm⟩
  have hi' := (S.Q.smooth.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt.eventually
    hi.eventually_nhds
  have hb : ∀ᶠ w in 𝓝 0, S.Q.b w ∈ Metric.ball 0 2 :=
    S.Q.smooth.diff.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by rw [S.Q.center]; exact S.hz))
  have h := continuous_snd.tendsto (t,(0:D n))
  filter_upwards [h.eventually hi',h.eventually hb,h.eventually S.Q.smooth,S.near] with u hu hb' hs hq
  have ht := hq.1.1
  have hl := hs.differentiableAt (by simp)
  refine ⟨ht,hb',hl,hu,?_⟩
  intro w
  constructor
  · rw [Normal.X,← jacobian_eq (hq.2.1.differentiableAt (by simp)),jacobian]
    change fderiv ℝ ((P u.1 ∘ A.p) ∘ S.Q.b) u.2 w = _
    rw [fderiv_comp _ ((A.sliceX ht hb').differentiableAt (by simp)) hl]
    rfl
  · rw [Normal.M,← jacobian_eq (hq.2.2.differentiableAt (by simp)),jacobian]
    change fderiv ℝ ((N u.1 ∘ A.p) ∘ S.Q.b) u.2 w = _
    rw [fderiv_comp _ ((A.sliceN ht hb').differentiableAt (by simp)) hl]
    rfl


omit [NeZero n] in
theorem shape_eq (i j : Fin n) : ∀ᶠ u in 𝓝 (t,(0:D n)),
    shape (S.W u) i j = -⟪Variation.D (S.v j) S.Q.M u,S.d i u⟫ := by
  filter_upwards [S.smoothX.perm (S.v i) (S.v j),S.d_normal j i] with u hu he
  change (⟪S.Q.M u,Variation.D (S.v i) (Variation.D (S.v j) S.Q.X) u⟫ +
    ⟪S.Q.M u,Variation.D (S.v j) (Variation.D (S.v i) S.Q.X) u⟫)/2 = _
  rw [hu]
  unfold d at he ⊢
  rw [he]
  ring

theorem principal : ∀ᶠ u in 𝓝 (t,(0:D n)), Principal (S.W u) (S.Q.curv k u) := by
  filter_upwards [S.near_coordinates,eventually_all.mpr
    (fun i => eventually_all.mpr (S.shape_eq i))] with u hu hs
  obtain ⟨ht,hz,_,hi,he⟩ := hu
  obtain ⟨B,_⟩ := A.principal S.f S.hJ ht hz
  refine principal_of_basis B S.B.basis _ hi ?_ ?_
  · intro i j
    rw [Frame.basis_apply,Frame.basis_apply,← (he _).1,← (he _).1]
    rfl
  · intro i j
    rw [Frame.basis_apply,Frame.basis_apply,← (he _).1,← (he _).2]
    exact hs i j

def toData : TraceExtension.Data (V n) E F (k t (A.p z)) where
  X := S.Q.X
  N := S.Q.M
  x := (t,0)
  T := time n
  v := S.v
  h := S.h
  K := S.Q.curv k
  smoothX := S.smoothX
  smoothN := S.smoothN
  smoothH := S.smoothH
  normal := S.unit
  radial := S.radial
  tangent i := (real_inner_comm _ _).trans (S.tangent i).self_of_nhds.2
  orthogonal := S.ortho
  sphere := S.sphere
  velocity := S.velocity
  gauss := S.gauss
  weingarten := S.weingarten
  rayleigh := S.rayleigh
  principal := S.principal
  convex := S.near.mono fun _ h => S.f.convex _ h.1 _

omit [NeZero n] in
theorem smooth_speed : Smooth (F ∘ S.Q.curv k) (t,0) := by
  have he : F ∘ S.Q.curv k =ᶠ[𝓝 (t,(0:D n))] fun u => ⟪Variation.D (time n) S.Q.X u,S.Q.M u⟫ := by
    filter_upwards [S.velocity,S.unit] with u hu hm
    rw [hu,real_inner_smul_left,hm,mul_one]
    rfl
  filter_upwards [he.eventuallyEq_nhds,Variation.smooth_inner (S.smoothX.d (time n)) S.smoothN]
    with u hu hh
  exact hh.congr_of_eventuallyEq hu

end Site
end AncientSphere.Bundle

