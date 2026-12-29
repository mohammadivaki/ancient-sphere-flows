module

public import AncientSphere.CircleMotion
public import AncientSphere.Barrier

/-!
# Frames and the polar axis of a convex curve

A pole can be chosen in the interior with the curve in its closed
hemisphere. To see this, project an interior point onto the closed
cone of vectors having nonnegative scalar product with every position.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere.Curve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Frame3 (X T N : E) : Prop where
  xx : ⟪X,X⟫ = 1
  tt : ⟪T,T⟫ = 1
  nn : ⟪N,N⟫ = 1
  xt : ⟪X,T⟫ = 0
  nx : ⟪N,X⟫ = 0
  tn : ⟪T,N⟫ = 0

namespace Frame3

variable {X T N : E} (h : Frame3 X T N)
include h

theorem tx : ⟪T,X⟫ = 0 := (real_inner_comm _ _).trans h.xt
theorem xn : ⟪X,N⟫ = 0 := (real_inner_comm _ _).trans h.nx
theorem nt : ⟪N,T⟫ = 0 := (real_inner_comm _ _).trans h.tn

theorem expand (dim : Module.finrank ℝ E = 3) (z : E) :
    z = ⟪X,z⟫ • X + ⟪T,z⟫ • T + ⟪N,z⟫ • N := by
  let f : Fin 3 → E := ![X,T,N]
  have ho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    have hn (a : E) (ha : ⟪a,a⟫ = 1) : ‖a‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at ha
      nlinarith [norm_nonneg a]
    fin_cases i <;> fin_cases j <;>
      simp [f,hn _ h.xx,hn _ h.tt,hn _ h.nn,h.xt,h.tx,h.xn,h.nx,h.tn,h.nt]
  have hs : ⊤ ≤ Submodule.span ℝ (range f) :=
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [dim])).ge
  have he := (OrthonormalBasis.mk ho hs).sum_repr z
  simp only [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_mk,Fin.sum_univ_three] at he
  exact he.symm

theorem squares (dim : Module.finrank ℝ E = 3) (z : E) :
    ⟪X,z⟫^2 + ⟪T,z⟫^2 + ⟪N,z⟫^2 = ⟪z,z⟫ := by
  have hh : ⟪X,z⟫^2 + ⟪T,z⟫^2 + ⟪N,z⟫^2 =
      ⟪⟪X,z⟫ • X + ⟪T,z⟫ • T + ⟪N,z⟫ • N,z⟫ := by
    simp only [inner_add_left,real_inner_smul_left,sq]
  rw [← h.expand dim z] at hh
  exact hh

end Frame3

/-- A pole in the interior whose closed hemisphere contains the curve. -/
theorem curve_pole [FiniteDimensional ℝ E] {X N : ℝ → E}
    (hs : ∀ x y, 0 ≤ ⟪X x,N y⟫) (hi : ∃ q : E, ∀ x, 0 < ⟪N x,q⟫) :
    ∃ e : E, ⟪e,e⟫ = 1 ∧ ∀ x, 0 ≤ ⟪X x,e⟫ ∧ 0 < ⟪N x,e⟫ := by
  obtain ⟨q,hq⟩ := hi
  let K := {v : E | ∀ x, 0 ≤ ⟪X x,v⟫}
  have hk : IsClosed K := by
    rw [show K = ⋂ x, {v : E | 0 ≤ ⟪X x,v⟫} by ext; simp [K]]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have hc : Convex ℝ K := by
    intro x hx y hy a b ha hb _ i
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  obtain ⟨v,hv,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (show K.Nonempty from ⟨0,fun _ => by simp⟩) hk.isComplete hc q
  have hn (x : ℝ) : 0 < ⟪N x,v⟫ := by
    have hh := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hmin (N x + v)
      (fun z => by rw [inner_add_right]; exact add_nonneg (hs z x) (hv z))
    rw [add_sub_cancel_right,real_inner_comm,inner_sub_right] at hh
    linarith [hq x]
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr (by intro h; simpa [h] using hn 0)
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne',one_pow]
  · intro x
    rw [real_inner_smul_right,real_inner_smul_right]
    exact ⟨mul_nonneg (inv_pos.mpr hp).le (hv x),mul_pos (inv_pos.mpr hp) (hn x)⟩

lemma unit_tangent {f : ℝ → E} {x : ℝ} {w : E}
    (hd : HasDerivAt f w x) (h : ∀ x, ⟪f x,f x⟫ = 1) : ⟪f x,w⟫ = 0 := by
  have hh : HasDerivAt (fun y => ⟪f y,f y⟫) 0 x :=
    (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq (Eventually.of_forall h)
  have he := (hd.inner ℝ hd).unique hh
  rw [real_inner_comm (f x)] at he
  linarith

/-- The angular speed of a simple equatorial projection integrates to one turn. -/
theorem one_turn {Y Z : ℝ → E} {ω : ℝ → ℝ} (hc : Continuous ω)
    (hp : ∀ x, 0 < ω x) (hY : ∀ x, HasDerivAt Y (ω x • Z x) x)
    (hZ : ∀ x, HasDerivAt Z (-(ω x) • Y x) x)
    (hu : ⟪Y 0,Y 0⟫ = 1) (ho : ⟪Y 1,Z 1⟫ = 0)
    (hclose : Y 1 = Y 0) (hfree : ∀ x ∈ Ioo (0:ℝ) 1, Y x ≠ Y 0) :
    ∃ θ : ℝ → ℝ, (∀ x, HasDerivAt θ (ω x) x) ∧ θ 1 = θ 0 + 2 * π := by
  let θ := fun x => ∫ y in (0:ℝ)..x, ω y
  have hd (x : ℝ) : HasDerivAt θ (ω x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hz : θ 0 = 0 := by simp [θ]
  have hθ : StrictMono θ :=
    strictMono_of_deriv_pos fun x => by rw [(hd x).deriv]; exact hp x
  let A := fun x => cos (θ x) • Y x - sin (θ x) • Z x
  have hA (x : ℝ) : HasDerivAt A 0 x := by
    apply (((hd x).cos.smul (hY x)).sub ((hd x).sin.smul (hZ x))).congr_deriv
    module
  have hrot (x : ℝ) : cos (θ x) • Y x - sin (θ x) • Z x = Y 0 := by
    have hh := isOpen_univ.is_const_of_deriv_eq_zero
      (convex_univ (𝕜 := ℝ) (E := ℝ)).isPreconnected
      (fun z _ => (hA z).differentiableAt.differentiableWithinAt)
      (fun z _ => (hA z).deriv) (mem_univ x) (mem_univ 0)
    simpa [A,hz] using hh
  have hc1 : cos (θ 1) = 1 := by
    have hh : ⟪Y 1,cos (θ 1) • Y 1 - sin (θ 1) • Z 1⟫ = ⟪Y 1,Y 0⟫ :=
      congrArg (fun w => ⟪Y 1,w⟫) (hrot 1)
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,ho,hclose,hu] at hh
    simpa using hh
  have hpos : 0 < θ 1 := hz ▸ hθ zero_lt_one
  refine ⟨θ,hd,?_⟩
  rw [hz,zero_add]
  apply le_antisymm
  · by_contra! h
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Ioo zero_le_one
      (show ContinuousOn θ (Icc 0 1) from fun z _ =>
        (hd z).continuousAt.continuousWithinAt)
      (show 2 * π ∈ Ioo (θ 0) (θ 1) from ⟨by linarith [pi_pos],h⟩)
    exact hfree x hx (by simpa [hx'] using hrot x)
  · by_contra! h
    exact hpos.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h).mp hc1)

end AncientSphere.Curve
