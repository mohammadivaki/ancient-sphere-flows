module

public import AncientSphere.Evolution
public import AncientSphere.Curve

/-!
# The evolution equations for a material curve

We work in the inward Frenet frame. At a fixed space-time point a
time-independent change of the curve parameter gives normal coordinates
for Lemma 2.1. The proof of Theorem 4.4 then uses its integral argument.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Curve

open Variation

abbrev Domain := ℝ × ℝ
def time : Domain := (1,0)
def space : Domain := (0,1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth convex ancient solution of (1.1) in a periodic material
parameter. X is the position on the unit sphere, T the unit tangent,
N the inward normal, v the length density and k the geodesic curvature.
Only the position is prescribed an evolution equation. -/
structure Material (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : Domain → E
  T : Domain → E
  N : Domain → E
  v : Domain → ℝ
  k : Domain → ℝ
  smoothX : ∀ p : Domain, p.1 < 0 → Smooth X p
  smoothT : ∀ p : Domain, p.1 < 0 → Smooth T p
  smoothN : ∀ p : Domain, p.1 < 0 → Smooth N p
  smoothV : ∀ p : Domain, p.1 < 0 → Smooth v p
  smoothK : ∀ p : Domain, p.1 < 0 → Smooth k p
  speed : ∀ p : Domain, p.1 < 0 → 0 < v p
  convex : ∀ p : Domain, p.1 < 0 → 0 ≤ k p
  unitX : ∀ p : Domain, p.1 < 0 → ⟪X p,X p⟫ = 1
  unitT : ∀ p : Domain, p.1 < 0 → ⟪T p,T p⟫ = 1
  unitN : ∀ p : Domain, p.1 < 0 → ⟪N p,N p⟫ = 1
  perpX : ∀ p : Domain, p.1 < 0 → ⟪N p,X p⟫ = 0
  perpT : ∀ p : Domain, p.1 < 0 → ⟪T p,N p⟫ = 0
  parameter : ∀ p : Domain, p.1 < 0 → D space X p = v p • T p
  tangent : ∀ p : Domain, p.1 < 0 → D space T p = v p • (-X p + k p • N p)
  normal : ∀ p : Domain, p.1 < 0 → D space N p = -k p • (v p • T p)
  velocity : ∀ p : Domain, p.1 < 0 → D time X p = k p • N p
  periodic_v : ∀ t < 0, Function.Periodic (fun x => v (t,x)) 1
  periodic_k : ∀ t < 0, Function.Periodic (fun x => k (t,x)) 1
  closed : ∀ t < 0, ClosedBoundary (fun x : J => X (t,x)) (fun x : J => N (t,x))

variable {p : Domain} {t x : ℝ}

theorem past (hp : p.1 < 0) : ∀ᶠ q in 𝓝 p, q.1 < 0 :=
  continuous_fst.continuousAt.eventually (gt_mem_nhds hp)

theorem slice_x {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Domain → A} (h : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun y => f (t,y)) (D space f (t,x)) x := by
  have hp : HasDerivAt (fun y => (t,y)) space x :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact h.hasFDerivAt.comp_hasDerivAt x hp

theorem slice_t {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Domain → A} (h : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun y => f (y,x)) (D time f (t,x)) t := by
  have hp : HasDerivAt (fun y => (y,x)) time t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact h.hasFDerivAt.comp_hasDerivAt t hp

namespace Material

variable (P : Material E)

/-- Arclength derivative of the curvature. -/
def u (p : Domain) := D space P.k p / P.v p

theorem smoothU (hp : p.1 < 0) : Smooth P.u p := by
  filter_upwards [(P.smoothK _ hp).d space,P.smoothV _ hp,past hp] with q hk hv hq
  exact hk.div hv (P.speed _ hq).ne'

theorem periodic_u (ht : t < 0) : P.u (t,1) = P.u (t,0) := by
  have he : (fun x : ℝ => P.k (t,x+1)) = fun x : ℝ => P.k (t,x) :=
    funext (P.periodic_k _ ht)
  have hc := (slice_x (P.smoothK (t,1) ht).diff).comp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).add_const 1) (by simp)
  have hd : HasDerivAt (fun x => P.k (t,x+1)) (D space P.k (t,1)) 0 := by
    simpa [Function.comp_def] using hc
  rw [he] at hd
  have hk := hd.unique (slice_x (P.smoothK _ ht).diff)
  have hv : P.v (t,1) = P.v (t,0) := by simpa using P.periodic_v _ ht 0
  rw [u,u,hv,hk]


/-- The spatial reparametrization is fixed in time. Its first two
derivatives make the arclength density one and its derivative zero at
the chosen point p. -/
def chart (p q : Domain) : Domain :=
  (p.1 + q.1,p.2 + q.2 / P.v p - D space P.v p * q.2^2 / (2 * P.v p^3))

def scale (p q : Domain) : ℝ := 1 / P.v p - D space P.v p * q.2 / P.v p^3
def w (p q : Domain) : ℝ := P.scale p q * P.v (P.chart p q)

@[simp] theorem center (p : Domain) : P.chart p 0 = p := by simp [chart]

theorem chart_smooth (p q : Domain) : ContDiffAt ℝ ∞ (P.chart p) q := by
  unfold chart
  fun_prop

theorem scale_smooth (p q : Domain) : ContDiffAt ℝ ∞ (P.scale p) q := by
  unfold scale
  fun_prop

theorem chart_past (hp : p.1 < 0) : ∀ᶠ q in 𝓝 (0 : Domain), (P.chart p q).1 < 0 := by
  have ht := (P.chart_smooth p 0).continuousAt.tendsto
  rw [P.center] at ht
  exact ht.eventually (past hp)

theorem chart_time (p q : Domain) : D time (P.chart p) q = time := by
  have h := slice_t ((P.chart_smooth p (q.1,q.2)).differentiableAt (by simp))
  have hd : HasDerivAt (fun y => P.chart p (y,q.2)) time q.1 :=
    ((hasDerivAt_id' q.1).const_add p.1).prodMk (hasDerivAt_const q.1 (P.chart p q).2)
  exact h.unique hd

theorem chart_space (p q : Domain) : D space (P.chart p) q = P.scale p q • space := by
  have h := slice_x ((P.chart_smooth p (q.1,q.2)).differentiableAt (by simp))
  have hd : HasDerivAt (fun y => P.chart p (q.1,y)) (0,P.scale p q) q.2 := by
    refine (hasDerivAt_const q.2 (p.1 + q.1)).prodMk ?_
    have hi := hasDerivAt_id' q.2
    convert ((hi.div_const (P.v p)).const_add p.2).sub
      (((hi.pow 2).const_mul (D space P.v p)).div_const (2 * P.v p^3)) using 1
    dsimp [scale]
    norm_num
    ring
  simpa [space] using h.unique hd

theorem pull_space {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Domain → A} {q : Domain} (hf : DifferentiableAt ℝ f (P.chart p q)) :
    D space (f ∘ P.chart p) q = P.scale p q • D space f (P.chart p q) := by
  rw [D,fderiv_comp _ hf ((P.chart_smooth p q).differentiableAt (by simp))]
  change fderiv ℝ f _ (D space (P.chart p) q) = _
  rw [P.chart_space,map_smul]
  rfl

theorem pull_time {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Domain → A} {q : Domain} (hf : DifferentiableAt ℝ f (P.chart p q)) :
    D time (f ∘ P.chart p) q = D time f (P.chart p q) := by
  rw [D,fderiv_comp _ hf ((P.chart_smooth p q).differentiableAt (by simp))]
  change fderiv ℝ f _ (D time (P.chart p) q) = _
  rw [P.chart_time]
  rfl


theorem pull_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Domain → A} (hf : Smooth f p) : Smooth (f ∘ P.chart p) 0 := by
  have ht := (P.chart_smooth p 0).continuousAt.tendsto
  rw [P.center] at ht
  filter_upwards [ht.eventually hf] with q hq
  exact hq.comp q (P.chart_smooth _ _)

theorem speed_one (hp : p.1 < 0) : P.w p 0 = 1 := by
  simp [w,scale,(P.speed _ hp).ne']

theorem w_diff (hp : p.1 < 0) : DifferentiableAt ℝ (P.w p) 0 :=
  ((P.scale_smooth _ _).differentiableAt (by simp)).mul (P.pull_smooth (P.smoothV _ hp)).diff

theorem speed_space (hp : p.1 < 0) : D space (P.w p) 0 = 0 := by
  have dh := slice_x ((P.scale_smooth p (0,0)).differentiableAt (by simp))
  have hs : D space (P.scale p) 0 = 0 - (D space P.v p * 1 / P.v p^3) :=
    dh.unique ((hasDerivAt_const _ _).sub (((hasDerivAt_id' (0 : ℝ)).const_mul
      (D space P.v p)).div_const (P.v p^3)))
  have hh : DifferentiableAt ℝ P.v (P.chart p 0) := by rw [P.center]; exact (P.smoothV _ hp).diff
  change D space (fun z => P.scale p z • (P.v ∘ P.chart p) z) 0 = _
  rw [d_smul _ ((P.scale_smooth _ _).differentiableAt (by simp))
    (P.pull_smooth (P.smoothV _ hp)).diff,hs,P.pull_space hh]
  simp [scale]
  field_simp [(P.speed _ hp).ne']
  ring

theorem speed_time (hp : p.1 < 0) : D time (P.w p) 0 = D time P.v p / P.v p := by
  have hs : D time (P.scale p) 0 = 0 :=
    (slice_t ((P.scale_smooth p (0,0)).differentiableAt (by simp))).unique
      (hasDerivAt_const (0 : ℝ) (P.scale p 0))
  have hh : DifferentiableAt ℝ P.v (P.chart p 0) := by rw [P.center]; exact (P.smoothV _ hp).diff
  change D time (fun z => P.scale p z • (P.v ∘ P.chart p) z) 0 = _
  rw [d_smul _ ((P.scale_smooth _ _).differentiableAt (by simp))
    (P.pull_smooth (P.smoothV _ hp)).diff,hs,P.pull_time hh]
  simp [scale,div_eq_mul_inv,mul_comm]


theorem line_velocity (hp : p.1 < 0) : D space (P.X ∘ P.chart p) =ᶠ[𝓝 0]
    fun z => P.w p z • P.T (P.chart p z) := by
  filter_upwards [P.chart_past hp] with z hz
  rw [P.pull_space (P.smoothX _ hz).diff,P.parameter _ hz,smul_smul]
  rfl

theorem acceleration (hp : p.1 < 0) : D2 space (P.X ∘ P.chart p) =ᶠ[𝓝 0] fun z =>
    D space (P.w p) z • P.T (P.chart p z) +
      (P.w p z)^2 • (-P.X (P.chart p z) + P.k (P.chart p z) • P.N (P.chart p z)) := by
  filter_upwards [D_congr_eventually space (P.line_velocity hp), P.chart_past hp] with z he hz
  have hd : DifferentiableAt ℝ (P.w p) z :=
    ((P.scale_smooth _ _).differentiableAt (by simp)).mul
      ((P.smoothV _ hz).diff.comp z ((P.chart_smooth p z).differentiableAt (by simp)))
  have ht := (P.smoothT _ hz).diff.comp z ((P.chart_smooth p z).differentiableAt (by simp))
  refine he.trans ?_
  change D space (fun y => P.w p y • (P.T ∘ P.chart p) y) z = _
  rw [d_smul _ hd ht,P.pull_space (P.smoothT _ hz).diff,P.tangent _ hz,
    smul_smul (P.scale p z),smul_smul,sq]
  rfl

theorem line_at_center (hp : p.1 < 0) : D space (P.X ∘ P.chart p) 0 = P.T p := by
  rw [(P.line_velocity hp).eq_of_nhds,P.speed_one hp,P.center,one_smul]

theorem acceleration_at_center (hp : p.1 < 0) :
    D2 space (P.X ∘ P.chart p) 0 = -P.X p + P.k p • P.N p := by
  rw [(P.acceleration hp).eq_of_nhds,P.speed_space hp,P.center,P.speed_one hp]
  simp


/-- The curve in the new parameter has a principal normal frame in the
sense of Lemma 2.1. -/
theorem frame (hp : p.1 < 0) :
    Frame (P.X ∘ P.chart p) (P.N ∘ P.chart p) 0 time (fun _ : Fin 1 => space)
      (P.k ∘ P.chart p) (fun _ => P.k p) (fun _ => P.k ∘ P.chart p) := by
  refine ⟨P.pull_smooth (P.smoothX _ hp),P.pull_smooth (P.smoothN _ hp),
    P.pull_smooth (P.smoothK _ hp),fun _ => P.pull_smooth (P.smoothK _ hp),
    (P.chart_past hp).mono (fun z hz => P.unitN _ hz),
    (P.chart_past hp).mono (fun z hz => P.perpX _ hz),?_,?_,
    (P.chart_past hp).mono (fun z hz => P.unitX _ hz),?_,?_,?_,?_⟩
  · intro i
    rw [P.line_at_center hp,Function.comp_apply,P.center]
    exact P.perpT p hp
  · intro i j
    rw [P.line_at_center hp,P.unitT _ hp,ite_eq_left (Subsingleton.elim i j)]
  · filter_upwards [P.chart_past hp] with z hz
    rw [P.pull_time (P.smoothX _ hz).diff,P.velocity _ hz]
    rfl
  · intro i j
    change D2 space _ _ = _
    rw [P.acceleration_at_center hp,ite_eq_left (Subsingleton.elim i j)]
    simp
  · intro i
    have hh : DifferentiableAt ℝ P.N (P.chart p 0) := by rw [P.center]; exact (P.smoothN _ hp).diff
    rw [P.pull_space hh,P.center,P.normal p hp,P.line_at_center hp,smul_comm (P.scale p 0),
      smul_smul]
    simp [scale,smul_smul,(P.speed _ hp).ne']
  · intro i
    filter_upwards [P.chart_past hp,P.acceleration hp,P.line_velocity hp] with z hz ha hv
    rw [ha,hv,Function.comp_apply,Function.comp_apply,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,inner_add_right,inner_neg_right,
      real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (P.T _) (P.N _),P.perpT _ hz,P.perpX _ hz,P.unitT _ hz,P.unitN _ hz]
    ring


/-- In dimension one the curvature speed is the ratio of the two forms.
Its linearization follows directly from the quotient rule. -/
theorem spectral (hp : p.1 < 0) :
    Spectral (P.X ∘ P.chart p) (P.N ∘ P.chart p) 0 (fun _ : Fin 1 => space)
      (P.k ∘ P.chart p) (fun _ => P.k p) (fun _ => 1)
      (fun U => U (true,0,0) / U (false,0,0)) := by
  let W := forms (P.X ∘ P.chart p) (P.N ∘ P.chart p) (fun _ : Fin 1 => space)
  let G := fun U : Forms 1 => U (true,0,0) / U (false,0,0)
  have hg : W 0 (false,0,0) = 1 := (P.frame hp).norm_tangent 0
  have hh : W 0 (true,0,0) = P.k p := by
    change ⟪(P.N ∘ P.chart p) 0,D2 space (P.X ∘ P.chart p) 0⟫ = _
    rw [P.acceleration_at_center hp,Function.comp_apply,P.center,inner_add_right,
      inner_neg_right,real_inner_smul_right,P.perpX _ hp,P.unitN _ hp]
    ring
  have hs : Smooth G (W 0) := by
    have hc : Continuous (fun U : Forms 1 => U (false,0,0)) := continuous_apply _
    filter_upwards [(hc.continuousAt (x := W 0)).eventually
      (lt_mem_nhds (by rw [hg]; norm_num : 0 < W 0 (false,0,0)))] with U hU
    unfold G
    refine ContDiffAt.div (f := fun U : Forms 1 => U (true,0,0))
      (g := fun U : Forms 1 => U (false,0,0)) ?_ ?_ (ne_of_gt hU) <;> fun_prop
  refine ⟨hs,?_,?_⟩
  · have hc : ContinuousAt (fun z => W z (false,0,0)) 0 :=
      (continuous_apply (false,(0 : Fin 1),(0 : Fin 1))).continuousAt.comp
        (P.frame hp).smooth_forms.diff.continuousAt
    filter_upwards [(P.frame hp).rayleigh 0,hc.eventually
      (lt_mem_nhds (by rw [hg]; norm_num : 0 < W 0 (false,0,0)))] with z hz hne
    change W z (true,0,0) = (P.k ∘ P.chart p) z * W z (false,0,0) at hz
    exact (eq_div_iff (ne_of_gt hne)).mpr hz.symm
  · intro U
    have ha (b : Bool) : HasDerivAt (fun z : ℝ => (W 0 + (z-0) • U) (b,0,0))
        (U (b,0,0)) 0 := by
      simpa [smul_eq_mul] using
        ((((hasDerivAt_id' (0 : ℝ)).sub_const 0).mul_const (U (b,0,0))).const_add (W 0 (b,0,0)))
    have hd := (ha true).div (ha false) (by simp [hg])
    have he := (line_derivative (r := 0) U hs.diff).unique hd
    change D U G (W 0) = _
    rw [he]
    simp [hg,hh]


/-- The metric variation in the proof of Lemma 2.1 gives the time
derivative of ds = v dx. -/
theorem density_evolution (hp : p.1 < 0) : D time P.v p = -(P.k p ^ 2 * P.v p) := by
  have he : (fun z => ⟪D space (P.X ∘ P.chart p) z,D space (P.X ∘ P.chart p) z⟫)
      =ᶠ[𝓝 0] fun z => P.w p z • P.w p z := by
    filter_upwards [P.chart_past hp,P.line_velocity hp] with z hz hv
    rw [hv,real_inner_smul_left,real_inner_smul_right,P.unitT _ hz,smul_eq_mul,mul_one]
  have h := (P.frame hp).metric_time 0
  rw [D_congr _ he,d_smul time (P.w_diff hp) (P.w_diff hp),P.speed_one hp,
    P.speed_time hp,Function.comp_apply,P.center,smul_eq_mul,smul_eq_mul] at h
  field_simp [(P.speed _ hp).ne'] at h
  linarith

theorem laplacian (hp : p.1 < 0) :
    D2 space (P.k ∘ P.chart p) 0 = D space P.u p / P.v p := by
  have he : D space (P.k ∘ P.chart p) =ᶠ[𝓝 0]
      fun z => P.w p z • (P.u ∘ P.chart p) z := by
    filter_upwards [P.chart_past hp] with z hz
    rw [P.pull_space (P.smoothK _ hz).diff,w,smul_eq_mul,smul_eq_mul,
      Function.comp_apply,u]
    field_simp [(P.speed _ hz).ne']
  have hu : DifferentiableAt ℝ P.u (P.chart p 0) := by rw [P.center]; exact (P.smoothU hp).diff
  rw [D2,D_congr _ he,d_smul _ (P.w_diff hp) (P.pull_smooth (P.smoothU hp)).diff,
    P.speed_space hp,P.speed_one hp,P.pull_space hu,P.center]
  simp [scale,div_eq_mul_inv,mul_comm]

/-- Equation (2.2) for the curve shortening flow on the unit sphere. -/
theorem curvature_evolution (hp : p.1 < 0) :
    D time P.k p = D space P.u p / P.v p + P.k p + P.k p ^ 3 := by
  have h := eq_2_2 (P.frame hp) (P.spectral hp)
  have hk : DifferentiableAt ℝ P.k (P.chart p 0) := by rw [P.center]; exact (P.smoothK _ hp).diff
  rw [P.pull_time hk,P.center] at h
  simp [boxAt,P.laplacian hp] at h
  linarith


/-- The two scalar evolution laws now follow from the material
parametrization. -/
def flow : Flow where
  v t x := P.v (t,x)
  k t x := P.k (t,x)
  u t x := P.u (t,x)
  du t x := D space P.u (t,x)
  speed t ht x _ := P.speed _ ht
  convex t ht x _ := P.convex _ ht
  cv p hp := (P.smoothV p hp.1).diff.continuousAt.continuousWithinAt
  ck p hp := (P.smoothK p hp.1).diff.continuousAt.continuousWithinAt
  cu p hp := ((P.smoothU hp.1).d space).diff.continuousAt.continuousWithinAt
  periodic _ ht := P.periodic_u ht
  spatial t ht x _ := slice_x (P.smoothU (p := (t,x)) ht).diff
  length_eq t ht x _ := by
    have hh := slice_t (P.smoothV (t,x) ht).diff
    rw [P.density_evolution ht] at hh
    exact hh
  curvature_eq t ht x _ := by
    have hh := slice_t (P.smoothK (t,x) ht).diff
    rw [P.curvature_evolution ht] at hh
    exact hh

end Material


/-- Geodesic polar coordinates for a convex slice. The vector e is the
pole, Y is the equatorial position and Z is the azimuthal unit vector.
The angle a describes the tangent in this frame. We do not prescribe
the derivatives of either the radius or the tangent angle. -/
structure PolarChart (P : Material E) (t : ℝ) where
  e : E
  Y : ℝ → E
  Z : ℝ → E
  r : ℝ → ℝ
  θ : ℝ → ℝ
  a : ℝ → ℝ
  unit : ⟪e,e⟫ = 1
  equatorial : ∀ x, ⟪Y x,e⟫ = 0
  perpendicular : ∀ x, ⟪Z x,e⟫ = 0
  orthogonal : ∀ x, ⟪Y x,Z x⟫ = 0
  norm : ∀ x, ⟪Z x,Z x⟫ = 1
  smooth_r : Differentiable ℝ r
  smooth_a : Differentiable ℝ a
  smooth_θ : Differentiable ℝ θ
  continuous_ω : Continuous (deriv θ)
  dY : ∀ x, HasDerivAt Y (deriv θ x • Z x) x
  position : ∀ x, P.X (t,x) = cos (r x) • e + sin (r x) • Y x
  tangent_radial : ∀ x, ⟪P.T (t,x),e⟫ = -sin (r x) * sin (a x)
  tangent_angular : ∀ x, ⟪P.T (t,x),Z x⟫ = cos (a x)
  normal_radial : ∀ x, ⟪P.N (t,x),e⟫ = sin (r x) * cos (a x)
  hemisphere : ∀ x ∈ J, 0 ≤ cos (r x)
  radial : ∀ x ∈ J, 0 < sin (r x)
  graph : ∀ x ∈ J, 0 < cos (a x)
  closed_r : r 1 = r 0
  closed_a : a 1 = a 0
  turn : θ 1 = θ 0 + 2 * π

namespace PolarChart

variable {P : Material E} (G : PolarChart P t)

theorem position_radial (x : ℝ) : ⟪P.X (t,x),G.e⟫ = cos (G.r x) := by
  rw [G.position,inner_add_left,real_inner_smul_left,real_inner_smul_left,G.unit,
    G.equatorial,mul_one,mul_zero,add_zero]

theorem velocity (ht : t < 0) (x : ℝ) :
    P.v (t,x) • P.T (t,x) =
      (-sin (G.r x) * deriv G.r x) • G.e +
      (sin (G.r x) • (deriv G.θ x • G.Z x) + (cos (G.r x) * deriv G.r x) • G.Y x) := by
  have hh := slice_x (P.smoothX (t,x) ht).diff
  rw [P.parameter _ ht] at hh
  have h := (G.smooth_r x).hasDerivAt
  have hu := (h.cos.smul_const G.e).add (h.sin.smul (G.dY x))
  exact hh.unique (hu.congr_of_eventuallyEq (Eventually.of_forall G.position))

theorem radial_derivative (ht : t < 0) (hx : x ∈ J) :
    deriv G.r x = P.v (t,x) * sin (G.a x) := by
  have hh := congrArg (fun z => ⟪z,G.e⟫) (G.velocity ht x)
  rw [real_inner_smul_left,G.tangent_radial,inner_add_left,real_inner_smul_left,
    G.unit,inner_add_left,real_inner_smul_left,real_inner_smul_left,G.perpendicular,
    real_inner_smul_left,G.equatorial] at hh
  apply mul_left_cancel₀ (G.radial x hx).ne'
  linarith

theorem angular_derivative (ht : t < 0) (x : ℝ) :
    deriv G.θ x * sin (G.r x) = P.v (t,x) * cos (G.a x) := by
  have hh := congrArg (fun z => ⟪z,G.Z x⟫) (G.velocity ht x)
  rw [real_inner_smul_left,G.tangent_angular,inner_add_left,real_inner_smul_left,
    real_inner_comm (G.Z x) G.e,G.perpendicular,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,G.norm,real_inner_smul_left,G.orthogonal] at hh
  linarith


theorem angle_derivative (ht : t < 0) (hx : x ∈ J) :
    deriv G.a x = cos (G.r x) * deriv G.θ x - P.k (t,x) * P.v (t,x) := by
  have hh := slice_x (P.smoothT (t,x) ht).diff
  rw [P.tangent _ ht] at hh
  have he := hh.inner ℝ (hasDerivAt_const x G.e)
  have he' := (((G.smooth_r x).hasDerivAt.sin.neg).mul (G.smooth_a x).hasDerivAt.sin)
  have heq := he.unique (he'.congr_of_eventuallyEq (Eventually.of_forall G.tangent_radial))
  rw [inner_zero_right,zero_add,Pi.neg_apply,real_inner_smul_left,inner_add_left,inner_neg_left,
    G.position_radial,real_inner_smul_left,G.normal_radial,G.radial_derivative ht hx] at heq
  apply mul_left_cancel₀ (mul_pos (G.radial x hx) (G.graph x hx)).ne'
  linear_combination heq -
    P.v (t,x) * cos (G.r x) * Real.sin_sq_add_cos_sq (G.a x) -
    cos (G.r x) * cos (G.a x) * G.angular_derivative ht x

/-- All differential relations for the integral proof of spherical
isoperimetry follow from the Frenet frame. -/
def polar (ht : t < 0) : Polar P.flow t where
  r := G.r
  θ := G.θ
  «ω» := deriv G.θ
  a := G.a
  hemisphere := G.hemisphere
  radial x hx := (G.radial _ hx).le
  graph x hx := (G.graph _ hx).le
  closed_r := G.closed_r
  closed_a := G.closed_a
  turn := G.turn
  dr x hx := by
    have hh := (G.smooth_r x).hasDerivAt
    rw [G.radial_derivative ht hx] at hh
    exact hh
  dθ x _ := (G.smooth_θ x).hasDerivAt
  cω := G.continuous_ω
  cr := G.smooth_r.continuous
  ca := G.smooth_a.continuous
  cv := continuous_iff_continuousAt.mpr fun x =>
    (slice_x (P.smoothV (t,x) ht).diff).continuousAt
  tangent x _ := G.angular_derivative ht x
  da x hx := by
    have hh := (G.smooth_a x).hasDerivAt
    rw [G.angle_derivative ht hx] at hh
    exact hh

end PolarChart
end AncientSphere.Curve

namespace AncientSphere

open Curve

/-- Theorem 4.4. The only convex ancient solutions of curve shortening
on the unit sphere are geodesic circles, including the stationary equator.
The endpoint c = 0 is an equator. -/
theorem theorem_4_4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Material E) (pol : ∀ s < 0, Nonempty (PolarChart P s)) {t : ℝ} (ht : t < 0) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c ∈ Ico (0 : ℝ) 1,
      (fun x => P.X (t,x)) '' J = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c} := by
  refine Curve.theorem_4_4 P.flow (fun s hs => ⟨(pol s hs).some.polar hs⟩) ht
    (X := fun x => P.X (t,x)) (N := fun x => P.N (t,x))
    (T := fun x => P.v (t,x) • P.T (t,x)) (P.closed _ ht) ?_ ?_
  · intro x _
    have hh := slice_x (P.smoothX (t,x) ht).diff
    rw [P.parameter _ ht] at hh
    exact hh
  · intro x _
    have hh := slice_x (P.smoothN (t,x) ht).diff
    rw [P.normal _ ht] at hh
    exact hh

end AncientSphere

