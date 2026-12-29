module

public import AncientSphere.CurveBoundary

/-!
# The Frenet equations for an embedded solution of curve shortening

The position is a smooth periodic immersion in the unit sphere. Its
supporting unit normals point into the convex region. We compute the
length density and curvature from the immersion and derive the
Frenet equations by differentiation. The supporting hemispheres give
nonnegative geodesic curvature by the second derivative test.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Curve

open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A convex embedded ancient solution of curve shortening on the unit
two-sphere, with material parameter of period one. The second derivative
in the normal direction is divided by the squared length density. -/
structure Shortening (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : Domain → E
  N : Domain → E
  dim : Module.finrank ℝ E = 3
  smooth : ∀ p : Domain, p.1 < 0 → ContDiffAt ℝ ∞ X p
  continuous : ∀ p : Domain, p.1 < 0 → ContinuousAt N p
  regular : ∀ p : Domain, p.1 < 0 → D space X p ≠ 0
  sphere : ∀ p : Domain, p.1 < 0 → ‖X p‖ = 1
  unit : ∀ p : Domain, p.1 < 0 → ‖N p‖ = 1
  tangent : ∀ p : Domain, p.1 < 0 → ⟪N p,X p⟫ = 0
  support : ∀ t < 0, ∀ x y, 0 ≤ ⟪X (t,x),N (t,y)⟫
  periodic : ∀ t < 0, Function.Periodic (fun x => X (t,x)) 1
  simple : ∀ t < 0, InjOn (fun x => X (t,x)) (Ico (0:ℝ) 1)
  motion : ∀ p : Domain, p.1 < 0 → D time X p =
    (⟪D2 space X p,N p⟫ / ‖D space X p‖^2) • N p

namespace Shortening

variable (P : Shortening E) {p : Domain} {t x : ℝ}

def v (p : Domain) := ‖D space P.X p‖
def T (p : Domain) := (P.v p)⁻¹ • D space P.X p
def k (p : Domain) := ⟪D2 space P.X p,P.N p⟫ / P.v p ^ 2

lemma smoothX (hp : p.1 < 0) : Smooth P.X p :=
  (past hp).mono fun q hq => P.smooth q hq

lemma speed (hp : p.1 < 0) : 0 < P.v p := norm_pos_iff.mpr (P.regular p hp)

lemma smoothV (hp : p.1 < 0) : Smooth P.v p := by
  filter_upwards [(P.smoothX hp).d space,past hp] with q hq hp'
  exact hq.norm ℝ (P.regular _ hp')

lemma smoothT (hp : p.1 < 0) : Smooth P.T p := by
  filter_upwards [P.smoothV hp,(P.smoothX hp).d space,past hp] with q hv hx hq
  exact (hv.inv (P.speed hq).ne').smul hx

lemma parameter (hp : p.1 < 0) : D space P.X p = P.v p • P.T p := by
  rw [T,smul_inv_smul₀ (P.speed hp).ne']

lemma derivX (ht : t < 0) (x : ℝ) :
    HasDerivAt (fun z => P.X (t,z)) (P.v (t,x) • P.T (t,x)) x := by
  rw [← P.parameter (p := (t,x)) ht]
  exact slice_x (P.smoothX ht).diff

lemma frame (hp : p.1 < 0) : Frame3 (P.X p) (P.T p) (P.N p) := by
  obtain ⟨t,x⟩ := p
  have ht : t < 0 := hp
  have hunit (z : ℝ) := inner_self_one (P.sphere (t,z) ht)
  refine ⟨hunit x,inner_self_one ?_,inner_self_one (P.unit _ ht),?_,P.tangent _ ht,?_⟩
  · rw [T,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (P.speed hp)).le]
    exact inv_mul_cancel₀ (P.speed hp).ne'
  · have hh := unit_tangent (P.derivX ht x) hunit
    rw [real_inner_smul_right] at hh
    exact (mul_eq_zero.mp hh).resolve_left (P.speed hp).ne'
  · have hm : IsLocalMin (fun y => ⟪P.X (t,y),P.N (t,x)⟫) x := by
      apply Eventually.of_forall
      intro y
      change ⟪P.X (t,x),P.N (t,x)⟫ ≤ _
      rw [real_inner_comm,P.tangent _ ht]
      exact P.support _ ht _ _
    have hh := hm.hasDerivAt_eq_zero ((P.derivX ht x).inner ℝ
      (hasDerivAt_const x (P.N (t,x))))
    rw [inner_zero_right,zero_add,real_inner_smul_left] at hh
    exact (mul_eq_zero.mp hh).resolve_left (P.speed hp).ne'

/-- The continuous choice of unit normal is automatically smooth. Locally
it is the normalized projection of a fixed vector on the normal line. -/
lemma smoothN (hp : p.1 < 0) : Smooth P.N p := by
  let n := P.N p
  let B := fun q => n - (⟪P.X q,n⟫ • P.X q + ⟪P.T q,n⟫ • P.T q)
  have hc : ContinuousAt (fun q => ⟪P.N q,n⟫) p :=
    (P.continuous _ hp).inner continuousAt_const
  have hn : 0 < ⟪P.N p,n⟫ := by rw [show n = P.N p from rfl,(P.frame hp).nn]; norm_num
  have hB : Smooth B p := by
    filter_upwards [P.smoothX hp,P.smoothT hp] with q hx ht
    exact contDiffAt_const.sub
      (((hx.inner ℝ contDiffAt_const).smul hx).add ((ht.inner ℝ contDiffAt_const).smul ht))
  have he : P.N =ᶠ[𝓝 p] fun q => ‖B q‖⁻¹ • B q := by
    filter_upwards [past hp,hc.eventually (lt_mem_nhds hn)] with q hq hpos
    have hh : B q = ⟪P.N q,n⟫ • P.N q :=
      sub_eq_iff_eq_add'.mpr ((P.frame hq).expand P.dim n)
    rw [hh,norm_smul,P.unit _ hq,Real.norm_of_nonneg hpos.le,mul_one,inv_smul_smul₀ hpos.ne']
  filter_upwards [hB,he.eventuallyEq_nhds,past hp] with q hb heq hq
  have hnq : B q ≠ 0 := by
    intro hz
    have hh := heq.eq_of_nhds
    simp [hz] at hh
    have hu := P.unit q hq
    simp [hh] at hu
  exact (((hb.norm ℝ hnq).inv (norm_ne_zero_iff.mpr hnq)).smul hb).congr_of_eventuallyEq heq

lemma smoothK (hp : p.1 < 0) : Smooth P.k p := by
  filter_upwards [smooth_inner (((P.smoothX hp).d space).d space) (P.smoothN hp),
    P.smoothV hp,past hp] with q hk hv hq
  exact hk.div (hv.pow 2) (pow_ne_zero _ (P.speed hq).ne')

private lemma d_orth {A B : Domain → E} (hA : Smooth A p) (hB : Smooth B p)
    {c : ℝ} (h : ∀ᶠ q in 𝓝 p, ⟪A q,B q⟫ = c) :
    ⟪D space A p,B p⟫ + ⟪A p,D space B p⟫ = 0 := by
  rw [← d_inner space hA.diff hB.diff,D_congr space (show (fun q => ⟪A q,B q⟫) =ᶠ[𝓝 p]
    fun _ => c from h)]
  simp [D]

lemma tangent_deriv (hp : p.1 < 0) :
    D space P.T p = P.v p • (-P.X p + P.k p • P.N p) := by
  have hf := P.frame hp
  have hx := d_orth (P.smoothX hp) (P.smoothT hp) ((past hp).mono fun _ hq => (P.frame hq).xt)
  rw [P.parameter hp,real_inner_smul_left,hf.tt,mul_one] at hx
  have ht := d_orth (P.smoothT hp) (P.smoothT hp) ((past hp).mono fun _ hq => (P.frame hq).tt)
  rw [real_inner_comm (P.T p)] at ht
  have ht' : ⟪P.T p,D space P.T p⟫ = 0 := by linarith
  have hk : ⟪P.N p,D space P.T p⟫ = P.k p * P.v p := by
    have hh : D space P.X =ᶠ[𝓝 p] fun q => P.v q • P.T q :=
      (past hp).mono fun _ hq => P.parameter hq
    rw [k,D2,D_congr space hh,d_smul space (P.smoothV hp).diff (P.smoothT hp).diff,
      inner_add_left,real_inner_smul_left,hf.tn,real_inner_smul_left,
      real_inner_comm (P.N p)]
    field_simp [(P.speed hp).ne']
    ring
  have he := hf.expand P.dim (D space P.T p)
  rw [eq_neg_of_add_eq_zero_right hx,ht',hk] at he
  rw [he]
  module

lemma normal_deriv (hp : p.1 < 0) :
    D space P.N p = -P.k p • (P.v p • P.T p) := by
  have hf := P.frame hp
  have hx := d_orth (P.smoothX hp) (P.smoothN hp) ((past hp).mono fun _ hq => (P.frame hq).xn)
  rw [P.parameter hp,real_inner_smul_left,hf.tn,mul_zero,zero_add] at hx
  have ht := d_orth (P.smoothT hp) (P.smoothN hp) ((past hp).mono fun _ hq => (P.frame hq).tn)
  rw [P.tangent_deriv hp,real_inner_smul_left,inner_add_left,inner_neg_left,hf.xn,
    real_inner_smul_left,hf.nn,neg_zero,zero_add,mul_one] at ht
  have hn := d_orth (P.smoothN hp) (P.smoothN hp) ((past hp).mono fun _ hq => (P.frame hq).nn)
  rw [real_inner_comm (P.N p)] at hn
  have hn' : ⟪P.N p,D space P.N p⟫ = 0 := by linarith
  have he := hf.expand P.dim (D space P.N p)
  rw [hx,eq_neg_of_add_eq_zero_right ht,hn'] at he
  rw [he]
  module

lemma curvature_nonneg (hp : p.1 < 0) : 0 ≤ P.k p := by
  obtain ⟨t,x⟩ := p
  let f := fun y : ℝ => ⟪P.X (t,x+y),P.N (t,x)⟫
  let g := fun y : ℝ => ⟪D space P.X (t,x+y),P.N (t,x)⟫
  have hm : IsLocalMin f 0 := by
    apply Eventually.of_forall
    intro y
    change f 0 ≤ f y
    simp only [f,add_zero,(P.frame hp).xn]
    exact P.support _ hp _ _
  have d (A : Domain → E) (hd : ∀ q : Domain, q.1 < 0 → Smooth A q) (y : ℝ) :
      HasDerivAt (fun z : ℝ => ⟪A (t,x+z),P.N (t,x)⟫)
        ⟪D space A (t,x+y),P.N (t,x)⟫ y := by
    have hh := (slice_x (hd (t,x+y) hp).diff).scomp y ((hasDerivAt_id' y).const_add x)
    simpa [Function.comp_def] using hh.inner ℝ (hasDerivAt_const y (P.N (t,x)))
  have dh : HasDerivAt g ⟪D2 space P.X (t,x),P.N (t,x)⟫ 0 := by
    simpa only [add_zero,g,D2] using d (D space P.X) (fun _ hq => (P.smoothX hq).d _) 0
  exact div_nonneg (second_variation_nonneg hm
    (Eventually.of_forall (d P.X (fun _ hq => P.smoothX hq))) dh) (sq_nonneg _)

/-- Periodicity of a spatial derivative follows by differentiating a translate. -/
private lemma periodic_d {A : Domain → E} (h : Function.Periodic (fun x => A (t,x)) 1)
    (hd : ∀ x, DifferentiableAt ℝ A (t,x)) :
    Function.Periodic (fun x => D space A (t,x)) 1 := by
  intro x
  have hh : HasDerivAt (fun y => A (t,y+1)) (D space A (t,x+1)) x := by
    simpa [Function.comp_def] using (slice_x (hd (x+1))).scomp x ((hasDerivAt_id' x).add_const 1)
  rw [show (fun y => A (t,y+1)) = fun y => A (t,y) from funext h] at hh
  exact hh.unique (slice_x (hd x))

lemma periodic_dX (ht : t < 0) :
    Function.Periodic (fun x => D space P.X (t,x)) 1 :=
  periodic_d (P.periodic _ ht) (fun _ => (P.smoothX ht).diff)

lemma periodic_v (ht : t < 0) : Function.Periodic (fun x => P.v (t,x)) 1 :=
  fun x => congrArg norm (P.periodic_dX ht x)

lemma periodic_T (ht : t < 0) : Function.Periodic (fun x => P.T (t,x)) 1 := by
  intro x
  change P.T (t,x+1) = P.T (t,x)
  rw [T,T,show P.v (t,x+1) = P.v (t,x) from P.periodic_v ht x,
    show D space P.X (t,x+1) = D space P.X (t,x) from P.periodic_dX ht x]

variable [FiniteDimensional ℝ E]

lemma interior (ht : t < 0) : ∃ q : E, ∀ x, 0 < ⟪P.N (t,x),q⟫ :=
  curve_interior P.dim (P.periodic _ ht) (P.derivX ht)
    (fun _ => P.speed ht) (fun _ => P.frame ht) (P.support _ ht)
    (continuous_iff_continuousAt.mpr fun x => (slice_x (P.smoothN (p := (t,x)) ht).diff).continuousAt)

lemma periodic_N (ht : t < 0) : Function.Periodic (fun x => P.N (t,x)) 1 := by
  obtain ⟨q,hq⟩ := P.interior ht
  intro x
  let c := ⟪P.N (t,x),P.N (t,x+1)⟫
  have he : P.N (t,x+1) = c • P.N (t,x) := by
    have hh := (P.frame (p := (t,x)) ht).expand P.dim (P.N (t,x+1))
    have hx : ⟪P.X (t,x),P.N (t,x+1)⟫ = 0 := by
      rw [← show P.X (t,x+1) = P.X (t,x) from P.periodic _ ht x]
      exact (P.frame ht).xn
    have hT : ⟪P.T (t,x),P.N (t,x+1)⟫ = 0 := by
      rw [← show P.T (t,x+1) = P.T (t,x) from P.periodic_T ht x]
      exact (P.frame ht).tn
    rw [hx,hT,zero_smul,zero_smul,zero_add,zero_add] at hh
    exact hh
  have hc : 0 < c := by
    have hh := hq (x+1)
    rw [he,real_inner_smul_left] at hh
    exact pos_of_mul_pos_left hh (hq x).le
  have hh := P.unit (t,x+1) ht
  rw [he,norm_smul,Real.norm_of_nonneg hc.le,P.unit _ ht,mul_one] at hh
  rw [hh,one_smul] at he
  exact he

lemma periodic_k (ht : t < 0) : Function.Periodic (fun x => P.k (t,x)) 1 := by
  have h := periodic_d (P.periodic_dX ht)
    (fun x => ((P.smoothX (p := (t,x)) ht).d space).diff)
  intro x
  change P.k (t,x+1) = P.k (t,x)
  rw [k,k,show D2 space P.X (t,x+1) = D2 space P.X (t,x) from h x,
    show P.N (t,x+1) = P.N (t,x) from P.periodic_N ht x,
    show P.v (t,x+1) = P.v (t,x) from P.periodic_v ht x]

lemma pole_exists (ht : t < 0) :
    ∃ e : E, ⟪e,e⟫ = 1 ∧ ∀ x, 0 ≤ ⟪P.X (t,x),e⟫ ∧ 0 < ⟪P.N (t,x),e⟫ :=
  curve_pole (P.support _ ht) (P.interior ht)

def atTime (t : ℝ) (ht : t < 0) : Slice E where
  X x := P.X (t,x)
  T x := P.T (t,x)
  N x := P.N (t,x)
  v x := P.v (t,x)
  e := (P.pole_exists ht).choose
  dim := P.dim
  unit := (P.pole_exists ht).choose_spec.1
  frame x := P.frame ht
  hem x := ((P.pole_exists ht).choose_spec.2 x).1
  inward x := ((P.pole_exists ht).choose_spec.2 x).2
  support := P.support _ ht
  derivX := P.derivX ht
  diffT x := (slice_x (P.smoothT (p := (t,x)) ht).diff).differentiableAt
  diffN x := (slice_x (P.smoothN (p := (t,x)) ht).diff).differentiableAt
  speed x := P.speed ht
  cont := continuous_iff_continuousAt.mpr fun x =>
    (slice_x (P.smoothV (p := (t,x)) ht).diff).continuousAt
  closedX := by simpa using P.periodic _ ht 0
  closedT := by simpa using P.periodic_T ht 0
  closedN := by simpa using P.periodic_N ht 0
  simple x hx h := hx.1.ne' (P.simple _ ht ⟨hx.1.le,hx.2⟩ ⟨le_rfl,zero_lt_one⟩ h)

/-- The material data of a convex solution, derived from the immersion. -/
def material : Material E where
  X := P.X
  N := P.N
  T := P.T
  v := P.v
  k := P.k
  smoothX _ h := P.smoothX h
  smoothN _ h := P.smoothN h
  smoothT _ h := P.smoothT h
  smoothV _ h := P.smoothV h
  smoothK _ h := P.smoothK h
  speed _ h := P.speed h
  convex _ h := P.curvature_nonneg h
  unitX _ h := (P.frame h).xx
  unitT _ h := (P.frame h).tt
  unitN _ h := (P.frame h).nn
  perpX := P.tangent
  perpT _ h := (P.frame h).tn
  parameter _ h := P.parameter h
  tangent _ h := P.tangent_deriv h
  normal _ h := P.normal_deriv h
  velocity := P.motion
  periodic_v _ h := P.periodic_v h
  periodic_k _ h := P.periodic_k h
  closed t h := (P.atTime t h).closed (P.periodic _ h)

/-- Derivation of the polar chart, including the total turn of 2π. -/
theorem chart (t : ℝ) (ht : t < 0) : Nonempty (PolarChart P.material t) := by
  let S := P.atTime t ht
  obtain ⟨θ,hθ,hturn⟩ := S.angle_exists
  have hw : deriv θ = S.angularSpeed := funext (fun x => (hθ x).deriv)
  exact ⟨{
    e := S.e
    Y := S.Y
    Z := S.Z
    r := S.r
    θ := θ
    a := S.a
    unit := S.unit
    equatorial := S.equatorial
    perpendicular := S.perp
    orthogonal := fun x => (S.frame_polar x).tn
    norm := fun x => (S.frame_polar x).nn
    smooth_r := S.diff_r
    smooth_a := S.diff_a
    smooth_θ := fun x => (hθ x).differentiableAt
    continuous_ω := hw.symm ▸ S.angularSpeed_cont
    dY := fun x => by rw [hw]; exact S.deriv_Y x
    position := S.position
    tangent_radial := S.tangent_radial
    tangent_angular := S.tangent_angular
    normal_radial := S.normal_radial
    hemisphere := fun x _ => by rw [S.cos_r]; exact S.hem x
    radial := fun x _ => S.sin_r x
    graph := fun x _ => S.cos_a x
    closed_r := S.closed_r
    closed_a := S.closed_a
    turn := hturn
  }⟩

end Shortening
end AncientSphere.Curve

namespace AncientSphere

/-- Theorem 4.4 for an embedded solution of curve shortening on the unit
sphere. The proof uses the monotone quantity K² + L², its backward
limit and the spherical isoperimetric inequality. -/
theorem theorem_4_4_embedded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Curve.Shortening E) :
    ∃ e : E, ‖e‖ = 1 ∧
      ((∀ t < 0, (fun x => P.X (t,x)) '' Curve.J = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}) ∧
        (∀ t < 0, ∀ x ∈ Curve.J, P.X (t,x) = P.X (-1,x)) ∨
      ∃ C ∈ Ioc (0 : ℝ) 1, StrictAntiOn (fun t => arccos (C * exp t)) (Iio (0:ℝ)) ∧
        ∀ t < 0, (fun x => P.X (t,x)) '' Curve.J = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = C * exp t}) :=
  theorem_4_4_motion P.material P.chart

end AncientSphere
