module

public import AncientSphere.Limit

/-!
# Rigidity of a weakly convex body in a closed hemisphere

Theorem 5.1 of Bryan, Ivaki and Scheuer, cited from [21].
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A spherical ball tangent at x and contained in D. The vector
A x + m points towards its centre, and A is the cotangent of its radius.
Every other point of the closed ball lies in the interior. -/
def InteriorSphere (D : Set E) (x : E) :=
  ∃ (m : E) (A : ℝ), ‖m‖ = 1 ∧ ⟪x,m⟫ = 0 ∧ 0 < A ∧
    ∀ z : E, ‖z‖ = 1 → A ≤ ⟪z,A • x + m⟫ → z ∈ D ∧ (z ≠ x → z ∈ interior D)

/-- Shrinking a tangent ball at the point x leaves x as the only possible
contact with the boundary. The cotangent of the radius increases from B to C. -/
theorem single_contact {K : Set E} {B : ℝ}
    (hull : ∀ w : E, (∀ n ∈ polar K, 0 ≤ ⟪w,n⟫) → w ∈ K) {x n : E} (hx : ‖x‖ = 1) {C : ℝ} (hBC : B < C)
    (hball : ∀ z : E, ‖z‖ = 1 → B ≤ ⟪z,B • x + n⟫ → z ∈ K) :
    ∀ z : E, ‖z‖ = 1 → C ≤ ⟪z,C • x + n⟫ → z ∈ K ∧ (z ≠ x → z ∈ interior K) := by
  intro z hz hcap
  by_cases he : z = x
  · subst z
    rw [inner_add_right,real_inner_smul_right,inner_self_one hx] at hcap
    exact ⟨hball x hx (by
      rw [inner_add_right,real_inner_smul_right,inner_self_one hx]; linarith),fun hn => (hn rfl).elim⟩
  have hne := he
  have hzx : ⟪z,x⟫ < 1 := by
    have hh := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    rw [norm_sub_sq_real,hz,hx] at hh
    linarith
  let S := {w : E | B * ‖w‖ < ⟪w,B • x + n⟫}
  have ho : IsOpen S := isOpen_lt (by fun_prop) (by fun_prop)
  have hzS : z ∈ S := by
    change B * ‖z‖ < ⟪z,B • x + n⟫
    rw [hz,inner_add_right,real_inner_smul_right]
    rw [inner_add_right,real_inner_smul_right] at hcap
    linarith [mul_pos (sub_pos.mpr hBC) (sub_pos.mpr hzx)]
  suffices hi : z ∈ interior K from ⟨interior_subset hi,fun _ => hi⟩
  refine interior_maximal (show S ⊆ K from ?_) ho hzS
  intro w hw
  change B * ‖w‖ < ⟪w,B • x + n⟫ at hw
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hw' := norm_pos_iff.mpr hw0
  have hn : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw'.ne']
  have hm := hball _ hn (by
    rw [real_inner_smul_left,inv_mul_eq_div,le_div_iff₀ hw']
    exact hw.le)
  apply hull
  intro p hp
  have hp' := hp.2 _ hm
  rw [real_inner_smul_left] at hp'
  exact nonneg_of_mul_nonneg_right hp' (inv_pos.mpr hw')


variable {D : Set E} {x m n e : E} {A : ℝ}

/-- Every supporting hemisphere at the point of tangency has the same
pole as the tangent hemisphere of the interior ball. -/
theorem sphere_support_unique (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hxm : ⟪x,m⟫ = 0)
    (hA : 0 < A) (hball : ∀ z : E, ‖z‖ = 1 → A ≤ ⟪z,A • x + m⟫ → z ∈ D)
    (hn : n ∈ polar D) (hxn : ⟪x,n⟫ = 0) : n = m := by
  let c := A • x + m
  let w := c - n
  let d := 1 - ⟪m,n⟫
  have hd : 0 ≤ d := sub_nonneg.mpr (le_one_inner hm hn.1)
  have hc : ‖c‖ ^ 2 = A^2 + 1 := by
    rw [show c = A • x + m from rfl,norm_add_sq_real,norm_smul,hx,hm,
      real_inner_smul_left,hxm,Real.norm_eq_abs,abs_of_pos hA]
    ring
  have hcn : ⟪c,n⟫ = 1 - d := by
    unfold c d
    rw [inner_add_left,real_inner_smul_left,hxn]
    ring
  have hw : ‖w‖ ^ 2 = A^2 + 2*d := by
    unfold w
    rw [norm_sub_sq_real,hc,hn.1,hcn]
    ring
  have hp : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hcw : ⟪w,c⟫ = A^2 + d := by
    unfold w
    rw [inner_sub_left,real_inner_comm c n,hcn,real_inner_self_eq_norm_sq,hc]
    ring
  have hz : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hl : A ≤ ⟪‖w‖⁻¹ • w,c⟫ := by
    rw [real_inner_smul_left,hcw,inv_mul_eq_div,le_div_iff₀ hp]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow,hw]
    nlinarith [sq_nonneg d]
  have hu := hn.2 _ (hball _ hz hl)
  rw [real_inner_smul_left,show w = c - n from rfl,inner_sub_left,hcn,
    inner_self_one hn.1] at hu
  have hd' := nonneg_of_mul_nonneg_right hu (inv_pos.mpr hp)
  have heq : ⟪m,n⟫ = 1 := by unfold d at hd'; linarith
  have hz' : ‖m-n‖^2 = 0 := by
    rw [norm_sub_sq_real,hm,hn.1,heq]
    norm_num
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz'))).symm


variable [FiniteDimensional ℝ E]

/-- Theorem 5.1. A closed convex spherical body with the interior sphere
condition along the equator is a hemisphere or lies in an open hemisphere. -/
theorem theorem_5_1 (hc : IsClosed D) (he : e ∈ polar D)
    (hull : ∀ x : E, (∀ m ∈ polar D, 0 ≤ ⟪x,m⟫) → x ∈ D)
    (hball : ∀ x ∈ D, ‖x‖ = 1 → ⟪x,e⟫ = 0 → InteriorSphere D x) :
    D = {x : E | 0 ≤ ⟪x,e⟫} ∨ ∃ (a : E) (b : ℝ), 0 < b ∧
      ∀ x ∈ D, ‖x‖ = 1 → b ≤ ⟪x,a⟫ := by
  by_cases hu : ∀ n ∈ polar D, n = e
  · left
    exact Subset.antisymm (fun x hx => he.2 x hx)
      (fun x hx => hull x fun m hm => by rw [hu m hm]; exact hx)
  push Not at hu
  obtain ⟨n,hn,hne⟩ := hu
  right
  have hpos (x : E) (hx : x ∈ D) (hx1 : ‖x‖ = 1) : 0 < ⟪x,e+n⟫ := by
    rw [inner_add_right]
    have hxe := he.2 _ hx
    have hxn := hn.2 _ hx
    by_contra! hle
    have hzero : ⟪x,e⟫ = 0 := by linarith
    obtain ⟨m,A,hm,hxm,hA,hB⟩ := hball _ hx hx1 hzero
    have heq := sphere_support_unique hx1 hm hxm hA (fun z hz hs => (hB z hz hs).1) he hzero
    exact hne ((sphere_support_unique hx1 hm hxm hA (fun z hz hs => (hB z hz hs).1) hn (by linarith)).trans heq.symm)
  let S := Metric.sphere (0 : E) 1 ∩ D
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right hc
  by_cases hs : S.Nonempty
  · obtain ⟨x,⟨hx,hxD⟩,hmin⟩ := hS.exists_isMinOn hs
      (f := fun z => ⟪z,e+n⟫) (continuous_id.inner continuous_const).continuousOn
    exact ⟨e+n,⟪x,e+n⟫,hpos _ hxD (by simpa using hx),
      fun z hz hz1 => hmin (show z ∈ S from ⟨by simpa using hz1,hz⟩)⟩
  exact ⟨e,1,one_pos,fun x hx hx1 => (hs ⟨x,by simpa using hx1,hx⟩).elim⟩

end AncientSphere

