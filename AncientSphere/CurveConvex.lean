module

public import AncientSphere.ConvexBoundary
public import AncientSphere.CurveFrenet

/-!
# Convex embedded curves on the two-sphere

Every tangent vector of a regular curve is obtained by a linear
change of parameter. The inward orientation of the normal therefore
determines the supporting hemisphere of the spherical convex region.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Curve

open Variation

theorem tangent_curves {X N W : ℝ → E} {K : Set E} (dim : Module.finrank ℝ E = 3)
    (h : ConvexSlice K X N) (hd : ∀ x, HasDerivAt X (W x) x)
    (hr : ∀ x, W x ≠ 0) (ho : ∀ x, ⟪N x,W x⟫ = 0) : TangentCurves X N := by
  intro x v hx hn
  let T := ‖W x‖⁻¹ • W x
  have hw := norm_pos_iff.mpr (hr x)
  have hX (y) := inner_self_one (h.point y).2
  have hf : Frame3 (X x) T (N x) := by
    refine ⟨hX x,inner_self_one ?_,inner_self_one (h.unit x),?_,
      (real_inner_comm _ _).trans (h.tangent x),?_⟩
    · rw [show T = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hw).le,
        inv_mul_cancel₀ hw.ne']
    · rw [show T = _ from rfl,real_inner_smul_right,unit_tangent (hd x) hX,mul_zero]
    · rw [real_inner_comm,show T = _ from rfl,real_inner_smul_right,ho,mul_zero]
  let a := ⟪T,v⟫ * ‖W x‖⁻¹
  have he : v = a • W x := by
    have hh := hf.expand dim v
    rw [hx,hn,zero_smul,zero_smul,zero_add,add_zero] at hh
    exact hh.trans (smul_smul _ _ _)
  let c := fun s : ℝ => x + a * s
  have hc : HasDerivAt c a 0 := by
    simpa only [c,mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add x)
  have hc0 : c 0 = x := by simp [c]
  refine ⟨X ∘ c,by rw [Function.comp_apply,hc0],Eventually.of_forall (fun s => ⟨c s,rfl⟩),?_⟩
  rw [he]
  exact ((show HasDerivAt X (W x) (c 0) by rw [hc0]; exact hd x).scomp 0 hc)

/-- A smooth embedded solution of curve shortening. Each slice bounds
a convex region on the sphere and N is the inward unit normal. -/
structure SmoothShortening (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : Domain → E
  N : Domain → E
  K : ℝ → Set E
  dim : Module.finrank ℝ E = 3
  smooth : ∀ p : Domain, p.1 < 0 → ContDiffAt ℝ ∞ X p
  continuous : ∀ p : Domain, p.1 < 0 → ContinuousAt N p
  regular : ∀ p : Domain, p.1 < 0 → D space X p ≠ 0
  perpendicular : ∀ p : Domain, p.1 < 0 → ⟪N p,D space X p⟫ = 0
  slices : ∀ t < 0, ConvexSlice (K t) (fun x => X (t,x)) (fun x => N (t,x))
  periodic : ∀ t < 0, Function.Periodic (fun x => X (t,x)) 1
  simple : ∀ t < 0, InjOn (fun x => X (t,x)) (Ico (0:ℝ) 1)
  motion : ∀ p : Domain, p.1 < 0 → D time X p =
    (⟪D2 space X p,N p⟫ / ‖D space X p‖^2) • N p

namespace SmoothShortening

variable (P : SmoothShortening E)

theorem tangents {t : ℝ} (ht : t < 0) :
    TangentCurves (fun x => P.X (t,x)) (fun x => P.N (t,x)) :=
  tangent_curves (W := fun x => D space P.X (t,x)) P.dim (P.slices _ ht)
    (fun x => slice_x ((P.smooth (t,x) ht).differentiableAt (by simp)))
    (fun x => P.regular (t,x) ht) (fun x => P.perpendicular (t,x) ht)

variable [FiniteDimensional ℝ E]

theorem support {t : ℝ} (ht : t < 0) (x y : ℝ) : 0 ≤ ⟪P.X (t,x),P.N (t,y)⟫ := by
  have b := (P.slices _ ht).body (P.tangents ht)
  exact (b.supports _ ⟨y,rfl⟩).2 _ (b.boundary _ ⟨x,rfl⟩)

def shortening : Shortening E where
  X := P.X
  N := P.N
  dim := P.dim
  smooth := P.smooth
  continuous := P.continuous
  regular := P.regular
  sphere p h := ((P.slices _ h).point p.2).2
  unit p h := (P.slices _ h).unit p.2
  tangent p h := (real_inner_comm _ _).trans ((P.slices _ h).tangent p.2)
  support _ ht := P.support ht
  periodic := P.periodic
  simple := P.simple
  motion := P.motion

end SmoothShortening
end Curve

/-- Theorem 4.4 for a smooth convex embedded curve on the unit sphere. -/
theorem theorem_4_4_smooth [FiniteDimensional ℝ E] (P : Curve.SmoothShortening E) :
    ∃ e : E, ‖e‖ = 1 ∧
      ((∀ t < 0, (fun x => P.X (t,x)) '' Curve.J = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}) ∧
        (∀ t < 0, ∀ x ∈ Curve.J, P.X (t,x) = P.X (-1,x)) ∨
      ∃ C ∈ Ioc (0 : ℝ) 1, StrictAntiOn (fun t => arccos (C * exp t)) (Iio (0:ℝ)) ∧
        ∀ t < 0, (fun x => P.X (t,x)) '' Curve.J = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = C * exp t}) :=
  theorem_4_4_embedded P.shortening

end AncientSphere
