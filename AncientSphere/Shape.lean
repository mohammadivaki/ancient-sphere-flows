module

public import AncientSphere.Barrier
public import AncientSphere.Limit
public import AncientSphere.Speed

/-!
# Principal directions and the mean curvature bound

At a point of the hypersurface choose an orthonormal principal frame and a
geodesic of the time slice with prescribed initial velocity. Differentiating
the two tangency relations determines the radial and normal components of
its ambient acceleration. For a convex hypersurface the trace of the shape
operator bounds its quadratic form.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type*} {n : ℕ}

/-- An orthonormal basis for the tangent space at p with inward normal m. -/
structure TangentFrame (p m : E) (U : Fin n → E) : Prop where
  ortho : Orthonormal ℝ U
  radial : ∀ i, ⟪p,U i⟫ = 0
  normal : ∀ i, ⟪m,U i⟫ = 0
  expand : ∀ v : E, ⟪p,v⟫ = 0 → ⟪m,v⟫ = 0 → v = ∑ i, ⟪v,U i⟫ • U i

/-- A geodesic of the hypersurface at one time, in a principal frame.
The acceleration has zero tangential projection and the components of
the derivative of the inward normal are the negatives of the components
of the shape operator. -/
structure PrincipalCurve (M : Set (E × E)) (p m : E) (U : Fin n → E) (k : Fin n → ℝ)
    (v : E) (γ ν V : ℝ → E) : Prop where
  point : γ 0 = p
  normal : ν 0 = m
  velocity : V 0 = v
  localCurve : ∀ᶠ s in 𝓝 (0 : ℝ), (γ s, ν s) ∈ M ∧ HasDerivAt γ (V s) s ∧
    ⟪γ s,V s⟫ = 0 ∧ ⟪ν s,V s⟫ = 0
  normalDiff : DifferentiableAt ℝ ν 0
  velocityDiff : DifferentiableAt ℝ V 0
  geodesic : ∀ i, ⟪deriv V 0,U i⟫ = 0
  shape : ∀ i, ⟪deriv ν 0,U i⟫ = -k i * ⟪v,U i⟫

/-- Principal frames and local geodesics on the time slices. -/
def TangentMap (J : Set ℝ) (M : ℝ → Set (E × E)) (P N : ℝ → X → E)
    (k : ℝ → X → Fin n → ℝ) : Prop :=
  ∀ t ∈ J, ∀ x, ∃ U : Fin n → E, TangentFrame (P t x) (N t x) U ∧
    ∀ v : E, ⟪P t x,v⟫ = 0 → ⟪N t x,v⟫ = 0 →
      ∃ γ ν V : ℝ → E, PrincipalCurve (M t) (P t x) (N t x) U (k t x) v γ ν V


namespace PrincipalCurve

variable {S : Set (E × E)} {p m v : E} {U : Fin n → E} {k : Fin n → ℝ}
variable {γ ν V : ℝ → E} (c : PrincipalCurve S p m U k v γ ν V)

include c

theorem point_deriv : HasDerivAt γ v 0 := by
  rw [← c.velocity]
  exact c.localCurve.self_of_nhds.2.1

theorem tangent : ⟪p,v⟫ = 0 ∧ ⟪m,v⟫ = 0 := by
  simpa only [c.point, c.normal, c.velocity] using c.localCurve.self_of_nhds.2.2

/-- The second fundamental form in the principal frame. -/
theorem quadratic (h : TangentFrame p m U) :
    -⟪deriv ν 0,v⟫ = ∑ i, k i * ⟪v,U i⟫ ^ 2 := by
  conv_lhs => rw [h.expand v c.tangent.1 c.tangent.2, inner_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right, c.shape]
  ring

theorem trace_bound (h : TangentFrame p m U) (hk : ∀ i, 0 ≤ k i)
    {H : ℝ} (hb : ∑ i, k i ≤ H) :
    -⟪deriv ν 0,v⟫ ≤ H * ‖v‖ ^ 2 := by
  rw [c.quadratic h]
  calc
    _ ≤ ∑ i, k i * ‖v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hle := abs_real_inner_le_norm v (U i)
      rw [h.ortho.norm_eq_one i, mul_one] at hle
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs] at hsq
      exact mul_le_mul_of_nonneg_left hsq (hk i)
    _ = (∑ i, k i) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)


private theorem radial_acceleration : ⟪p,deriv V 0⟫ = -‖v‖ ^ 2 := by
  have hd : HasDerivAt (fun s => ⟪γ s,V s⟫) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (c.localCurve.mono fun _ h => h.2.2.1)
  have he := (c.point_deriv.inner ℝ c.velocityDiff.hasDerivAt).unique hd
  rw [c.point, c.velocity, real_inner_self_eq_norm_sq] at he
  linarith

private theorem normal_acceleration : ⟪m,deriv V 0⟫ = -⟪deriv ν 0,v⟫ := by
  have hd : HasDerivAt (fun s => ⟪ν s,V s⟫) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (c.localCurve.mono fun _ h => h.2.2.2)
  have he := (c.normalDiff.hasDerivAt.inner ℝ c.velocityDiff.hasDerivAt).unique hd
  rw [c.normal, c.velocity] at he
  linarith

/-- Ambient acceleration of a geodesic in a time slice of the unit sphere. -/
theorem acceleration (h : TangentFrame p m U)
    (hp : ‖p‖ = 1) (hm : ‖m‖ = 1) (ho : ⟪p,m⟫ = 0) :
    HasDerivAt V ((-‖v‖ ^ 2) • p + (∑ i, k i * ⟪v,U i⟫ ^ 2) • m) 0 := by
  let R := deriv V 0 - ((-‖v‖ ^ 2) • p + (∑ i, k i * ⟪v,U i⟫ ^ 2) • m)
  have hpR : ⟪p,R⟫ = 0 := by
    unfold R
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      inner_self_one hp,ho,c.radial_acceleration]
    ring
  have hmR : ⟪m,R⟫ = 0 := by
    unfold R
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      inner_self_one hm,real_inner_comm p m,ho,c.normal_acceleration,c.quadratic h]
    ring
  have hR : R = 0 := by
    have hh := h.expand R hpR hmR
    have hU (i : Fin n) : ⟪R,U i⟫ = 0 := by
      simp [R, inner_sub_left, inner_add_left, real_inner_smul_left, h.radial, h.normal,
        c.geodesic]
    simpa only [hU, zero_smul, Finset.sum_const_zero] using hh
  exact c.velocityDiff.hasDerivAt.congr_deriv (sub_eq_zero.mp hR)

end PrincipalCurve


variable {F : (Fin n → ℝ) → ℝ} {M : ℝ → Set (E × E)}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ}
variable {J : Set ℝ}

theorem Speed.on_diagonal (h : Speed F) : Round.Speed (diag F) := by
  refine ⟨h.zero, fun {_} hk => h.pos _ (fun _ => hk), ?_, ?_⟩
  · intro x hx y hy hxy
    exact h.mono (show (fun _ : Fin n => x) ∈ Ici (0 : Fin n → ℝ) from
      fun _ => (show 0 < x from hx).le) (show (fun _ : Fin n => y) ∈ Ici (0 : Fin n → ℝ) from
      fun _ => (show 0 < y from hy).le) (fun _ => hxy)
  · exact h.cont.comp (f := fun z : ℝ => fun _ : Fin n => z) (by fun_prop)
      (fun z hz _ => (show 0 < z from hz).le)

namespace TangentMap

variable (hs : TangentMap J M P N k)
include hs

theorem tangent (himage : ∀ t ∈ J, M t = range (fun x => (P t x,N t x)))
    (t : ℝ) (ht : t ∈ J) (x : X) (v : E)
    (hp : ⟪P t x,v⟫ = 0) (hn : ⟪N t x,v⟫ = 0) :
    ∃ γ : ℝ → E, γ 0 = P t x ∧ (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ range (P t)) ∧
      HasDerivAt γ v 0 := by
  obtain ⟨U,_,curves⟩ := hs t ht x
  obtain ⟨γ,ν,V,c⟩ := curves v hp hn
  refine ⟨γ,c.point,?_,c.point_deriv⟩
  filter_upwards [c.localCurve] with s h
  obtain ⟨y,hy⟩ := (show (γ s, ν s) ∈ range (fun x => (P t x,N t x)) by
    rw [← himage t ht]; exact h.1)
  exact ⟨y,congrArg Prod.fst hy⟩


theorem principal (himage : ∀ t ∈ J, M t = range (fun x => (P t x,N t x)))
    (hp : ∀ t ∈ J, ∀ x, ‖P t x‖ = 1) (hn : ∀ t ∈ J, ∀ x, ‖N t x‖ = 1)
    (ho : ∀ t ∈ J, ∀ x, ⟪P t x,N t x⟫ = 0)
    (t : ℝ) (ht : t ∈ J) (x : X) (i : Fin n) :
    ∃ γ V : ℝ → E, γ 0 = P t x ∧ ‖V 0‖ = 1 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ range (P t) ∧ HasDerivAt γ (V s) s) ∧
      HasDerivAt V (-P t x + k t x i • N t x) 0 := by
  obtain ⟨U,hU,curves⟩ := hs t ht x
  obtain ⟨γ,ν,V,c⟩ := curves (U i) (hU.radial i) (hU.normal i)
  refine ⟨γ,V,c.point,by rw [c.velocity,hU.ortho.norm_eq_one i],?_,?_⟩
  · filter_upwards [c.localCurve] with s h
    obtain ⟨y,hy⟩ := (show (γ s, ν s) ∈ range (fun x => (P t x,N t x)) by
      rw [← himage t ht]; exact h.1)
    exact ⟨⟨y,congrArg Prod.fst hy⟩,h.2.1⟩
  · have he : (∑ j, k t x j * ⟪U i,U j⟫ ^ 2) = k t x i := by
      rw [Finset.sum_eq_single i]
      · simp [hU.ortho.norm_eq_one i]
      · intro j _ hj
        rw [hU.ortho.inner_eq_zero hj.symm]
        ring
      · simp
    simpa only [he, hU.ortho.norm_eq_one i, one_pow, neg_one_smul] using
      c.acceleration hU (hp t ht x) (hn t ht x) (ho t ht x)

variable [TopologicalSpace X]

/-- The spatial variations in spherical comparison follow from the principal
frames and geodesics of the time slices. -/
theorem outerGeometry (hF : Speed F)
    (hc : ContinuousOn (Function.uncurry P) (J ×ˢ univ))
    (himage : ∀ t ∈ J, M t = range (fun x => (P t x,N t x)))
    (hp : ∀ t ∈ J, ∀ x, ‖P t x‖ = 1) (hn : ∀ t ∈ J, ∀ x, ‖N t x‖ = 1)
    (ho : ∀ t ∈ J, ∀ x, ⟪P t x,N t x⟫ = 0)
    (hk : ∀ t ∈ J, ∀ x i, 0 ≤ k t x i)
    (hmotion : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => P s x) (F (k t x) • N t x) t) :
    OuterGeometry F M P N k J :=
  ⟨hF.on_diagonal,hF.mono,hc,himage,hp,hn,ho,hk,hmotion,hs.tangent himage,
    hs.principal himage hp hn ho⟩

end TangentMap


variable [TopologicalSpace X] [CompactSpace X] [Nonempty X]

theorem shape_bound_on (h : OuterGeometry F M P N k J)
    (hc : ContinuousOn (Function.uncurry N) (J ×ˢ univ))
    (hs : TangentMap J M P N k) {t H : ℝ} (ht : t ∈ J)
    (hb : ∀ x, ∑ i, k t x i ≤ H) : NormalLift (M t) H := by
  have hp : Continuous (P t) :=
    h.cont.comp_continuous (f := fun x => (t,x)) (by fun_prop) (fun _ => ⟨ht,mem_univ _⟩)
  have hn : Continuous (N t) :=
    hc.comp_continuous (f := fun x => (t,x)) (by fun_prop) (fun _ => ⟨ht,mem_univ _⟩)
  have hcmp : IsCompact (M t) := by
    rw [h.image t ht]
    exact isCompact_range (hp.prodMk hn)
  have hne : (M t).Nonempty := by
    rw [h.image t ht]
    exact range_nonempty _
  have hpos : 0 ≤ H := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (Finset.sum_nonneg fun i _ => h.nonneg t ht x i).trans (hb x)
  refine ⟨hcmp,hne,hpos,?_,?_,?_,?_⟩
  · rw [h.image t ht]
    rintro _ ⟨x,rfl⟩
    exact h.point t ht x
  · rw [h.image t ht]
    rintro _ ⟨x,rfl⟩
    exact h.normal t ht x
  · rw [h.image t ht]
    rintro _ ⟨x,rfl⟩
    exact h.orth t ht x
  intro p hpm v hpx hnx
  rw [h.image t ht] at hpm
  obtain ⟨x,rfl⟩ := hpm
  obtain ⟨U,hU,curves⟩ := hs t ht x
  obtain ⟨γ,ν,V,c⟩ := curves v hpx hnx
  exact ⟨γ,ν,deriv ν 0,c.point,c.normal,c.localCurve.mono (fun _ hl => hl.1),
    c.point_deriv,c.normalDiff.hasDerivAt,c.trace_bound hU (h.nonneg t ht x) (hb x)⟩

/-- For the convex flow of Theorem 1.2 a mean curvature bound controls
the second fundamental form at each point. -/
theorem shape_bound (h : OuterGeometry F M P N k)
    (hc : ContinuousOn (Function.uncurry N) (Round.times (diag F) ×ˢ univ))
    (hs : TangentMap (Round.times (diag F)) M P N k)
    {t H : ℝ} (ht : t ∈ Round.times (diag F)) (hb : ∀ x, ∑ i, k t x i ≤ H) :
    NormalLift (M t) H :=
  shape_bound_on h hc hs ht hb

end AncientSphere

