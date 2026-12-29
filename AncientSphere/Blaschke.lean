module

public import AncientSphere.Rolling

/-!
# The Euclidean rolling ball theorem

We work in the hyperplane perpendicular to y. Orient the normals inward.
For each supporting plane, minimize the signed distance from the centres of
the proposed balls to this plane. The curvature bound forces the two normals
to be parallel at an extremum. The inscribed ball rules out a violation when
they point in opposite directions.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A compact, convex Euclidean hypersurface in the plane normal to y, with
its inward unit normal, an inscribed ball and an upper curvature bound. -/
structure EuclideanLift (M : Set (E × E)) (y : E) (H ε : ℝ) : Prop where
  compact : IsCompact M
  nonempty : M.Nonempty
  normal : ∀ p ∈ M, ‖p.2‖ = 1
  plane : ∀ p ∈ M, ⟪p.2,y⟫ = 0
  support : ∀ p ∈ M, ∀ q ∈ M, 0 ≤ ⟪q.1 - p.1,p.2⟫
  inradius : ∀ p ∈ M, ε ≤ -⟪p.1,p.2⟫
  curve : ∀ p ∈ M, ∀ v : E, ⟪y,v⟫ = 0 → ⟪p.2,v⟫ = 0 →
    ∃ (X N : ℝ → E) (w : E), X 0 = p.1 ∧ N 0 = p.2 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), (X s,N s) ∈ M) ∧ HasDerivAt X v 0 ∧ HasDerivAt N w 0 ∧
      -⟪w,v⟫ ≤ H * ‖v‖ ^ 2

namespace EuclideanLift

variable {M : Set (E × E)} {y : E} {H ε A : ℝ}

private def distance (A : ℝ) (q : E × E) (p : E × E) :=
  ⟪p.2,q.2⟫ + A * ⟪p.1,q.2⟫

/-- At the least distance the two normal lines are parallel. -/
private theorem parallel (h : EuclideanLift M y H ε) (ha : H < A)
    {p q : E × E} (hp : p ∈ M) (hq : q ∈ M)
    (hmin : IsMinOn (distance A q) M p) :
    q.2 = p.2 ∨ q.2 = -p.2 := by
  let v := q.2 - ⟪p.2,q.2⟫ • p.2
  have he : q.2 = v + ⟪p.2,q.2⟫ • p.2 := (sub_add_cancel _ _).symm
  have hvy : ⟪y,v⟫ = 0 := by
    rw [real_inner_comm]
    simp [v,inner_sub_left,real_inner_smul_left,h.plane _ hp,h.plane _ hq]
  have hvn : ⟪p.2,v⟫ = 0 := by
    simp [v,inner_sub_right,real_inner_smul_right,h.normal _ hp]
  obtain ⟨X,N,w,hX,hN,hm,dX,dN,hw⟩ := h.curve p hp v hvy hvn
  have hnorm : HasDerivAt (fun s => ⟪N s,N s⟫) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
      (hm.mono fun s hs => inner_self_one (h.normal _ hs))
  have hd := (dN.inner ℝ dN).unique hnorm
  rw [hN,real_inner_comm w] at hd
  have hw0 : ⟪w,p.2⟫ = 0 := by linarith
  have hloc : IsLocalMin (fun s => distance A q (X s,N s)) 0 := by
    apply hm.mono
    intro s hs
    change distance A q (X 0,N 0) ≤ distance A q (X s,N s)
    rw [hX,hN]
    exact hmin hs
  have d := hloc.hasDerivAt_eq_zero
    ((dN.inner ℝ (hasDerivAt_const _ q.2)).add
      ((dX.inner ℝ (hasDerivAt_const _ q.2)).const_mul A))
  have hvq : ⟪v,q.2⟫ = ‖v‖ ^ 2 := by
    conv_lhs => rhs; rw [he]
    rw [inner_add_right,real_inner_smul_right,real_inner_comm p.2 v,hvn,
      real_inner_self_eq_norm_sq,mul_zero,add_zero]
  have hwq : ⟪w,q.2⟫ = ⟪w,v⟫ := by
    conv_lhs => rhs; rw [he]
    rw [inner_add_right,real_inner_smul_right,hw0,mul_zero,add_zero]
  simp only [inner_zero_right,zero_add,hvq,hwq] at d
  have hv : v = 0 := by
    by_contra hn
    have := mul_lt_mul_of_pos_right ha (sq_pos_of_pos (norm_pos_iff.mpr hn))
    linarith
  rw [hv,zero_add] at he
  have hnorm' := congrArg norm he
  rw [h.normal _ hq,norm_smul,h.normal _ hp,mul_one,Real.norm_eq_abs] at hnorm'
  rcases le_total 0 ⟪p.2,q.2⟫ with hpos | hneg
  · rw [abs_of_nonneg hpos] at hnorm'
    left
    rwa [← hnorm',one_smul] at he
  · rw [abs_of_nonpos hneg] at hnorm'
    right
    rwa [show ⟪p.2,q.2⟫ = -1 by linarith,neg_one_smul] at he


theorem centre_estimate (h : EuclideanLift M y H ε)
    (ha : H < A) (ha' : 1 ≤ A) (haε : 2 ≤ A * ε)
    (p : E × E) (hp : p ∈ M) (q : E × E) (hq : q ∈ M) :
    1 ≤ ⟪p.2,q.2⟫ + A * ⟪p.1 - q.1,q.2⟫ := by
  obtain ⟨r,hr,hmin⟩ := h.compact.exists_isMinOn h.nonempty (f := distance A q)
    (by unfold distance; fun_prop)
  have he : distance A q r ≤ distance A q p := hmin hp
  have ha0 : 0 ≤ A := by linarith
  have hb : 1 + A * ⟪q.1,q.2⟫ ≤ distance A q r := by
    rcases h.parallel ha hr hq hmin with hsame | hopp
    · have hsup := h.support q hq r hr
      rw [inner_sub_left] at hsup
      unfold distance
      rw [← hsame,inner_self_one (h.normal _ hq)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_nonneg.mp hsup) ha0) _
    · have hq' := h.inradius _ hq
      have hr' := h.inradius _ hr
      have horth : ⟪r.2,q.2⟫ = -1 := by rw [hopp,inner_neg_right,inner_self_one (h.normal _ hr)]
      have hs : ε ≤ ⟪r.1,q.2⟫ := by rw [hopp, inner_neg_right]; exact hr'
      unfold distance
      rw [horth]
      nlinarith [mul_le_mul_of_nonneg_left hs ha0, mul_le_mul_of_nonneg_left hq' ha0]
  unfold distance at hb he
  rw [inner_sub_left]
  linarith

/-- Blaschke's interior rolling ball theorem. Every supporting half-space
contains the closed ball with radius 1/A tangent at p. -/
theorem blaschke (h : EuclideanLift M y H ε) (_hy : ‖y‖ = 1) (_he : 0 < ε)
    (ha : H < A) (ha' : 1 ≤ A) (haε : 2 ≤ A * ε) :
    ∀ p ∈ M, ∀ z : E, ‖z - (p.1 + A⁻¹ • p.2)‖ ≤ A⁻¹ →
      ∀ q ∈ M, 0 ≤ ⟪z - q.1,q.2⟫ := by
  intro p hp z hz q hq
  have hA : 0 < A := by linarith
  have hb := h.centre_estimate ha ha' haε p hp q hq
  have hc := abs_real_inner_le_norm (z - (p.1 + A⁻¹ • p.2)) q.2
  rw [h.normal _ hq,mul_one] at hc
  have hd := (abs_le.mp (hc.trans hz)).1
  rw [inner_sub_left, inner_add_left, real_inner_smul_left] at hd
  rw [inner_sub_left] at hb ⊢
  field_simp at hd
  apply nonneg_of_mul_nonneg_right _ hA
  linarith

end EuclideanLift
end AncientSphere

