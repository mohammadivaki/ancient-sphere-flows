module

public import AncientSphere.Pinching

/-!
# Curve shortening on the sphere

Bryan, Ivaki and Scheuer, §4, Theorem 4.4. The integration variable labels
points on the curve, with the length element given by `v dx`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Real
open scoped Interval
namespace AncientSphere.Curve

abbrev J : Set ℝ := Icc 0 1

/-- Regularity, periodicity and evolution in a fixed material parameter.
Here `u` is the arclength derivative of the curvature. -/
structure Flow where
  v : ℝ → ℝ → ℝ
  k : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  du : ℝ → ℝ → ℝ
  speed : ∀ t < 0, ∀ x ∈ J, 0 < v t x
  convex : ∀ t < 0, ∀ x ∈ J, 0 ≤ k t x
  cv : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Iio 0 ×ˢ J)
  ck : ContinuousOn (fun p : ℝ × ℝ => k p.1 p.2) (Iio 0 ×ˢ J)
  cu : ContinuousOn (fun p : ℝ × ℝ => du p.1 p.2) (Iio 0 ×ˢ J)
  periodic : ∀ t < 0, u t 1 = u t 0
  spatial : ∀ t < 0, ∀ x ∈ J, HasDerivAt (u t) (du t x) x
  length_eq : ∀ t < 0, ∀ x ∈ J, HasDerivAt (fun s => v s x) (-(k t x ^ 2 * v t x)) t
  curvature_eq : ∀ t < 0, ∀ x ∈ J, HasDerivAt (fun s => k s x)
    (du t x / v t x + k t x + k t x ^ 3) t

variable {t : ℝ}

theorem slice {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Iio 0 ×ˢ J)) (ht : t < 0) :
    ContinuousOn (f t) J :=
  hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)

/-- Differentiate a smooth family of integrals on the fixed parameter interval. -/
theorem derivative_integral {f g : ℝ → ℝ → ℝ}
    (cf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Iio 0 ×ˢ J))
    (cg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Iio 0 ×ˢ J))
    (hd : ∀ t < 0, ∀ x ∈ J, HasDerivAt (fun s => f s x) (g t x) t) (ht : t < 0) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..1, f s x) (∫ x in (0 : ℝ)..1, g t x) t := by
  let S := Icc (t-1) (t/2)
  have hs : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hi : ∀ s ∈ S, s < 0 := fun s h => h.2.trans_lt (by linarith)
  have hsub : S ×ˢ J ⊆ Iio 0 ×ˢ J := fun p hp => ⟨hi _ hp.1,hp.2⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (cg.mono hsub)
  have hI : ∀ s < 0, IntegrableOn (f s) (Ioc 0 1) := fun s hn =>
    (slice cf hn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => B) hs ?_ (hI t ht)
    ((slice cg ht).integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    ?_ (integrable_const _) ?_).2
  · filter_upwards [hs] with s h using (hI _ (hi s h)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s h
    exact hB (s,x) ⟨h,Ioc_subset_Icc_self hx⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s h
    exact hd s (hi s h) x (Ioc_subset_Icc_self hx)

namespace Flow

variable (P : Flow)

def L (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, P.v t x
def K (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, P.k t x * P.v t x
def energy (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, P.k t x ^ 2 * P.v t x
def q (t : ℝ) : ℝ := P.K t ^ 2 + P.L t ^ 2

theorem length_pos (ht : t < 0) : 0 < P.L t := by
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) zero_lt_one continuousOn_const (slice P.cv ht)
    (fun x hx => (P.speed t ht x (Ioc_subset_Icc_self hx)).le)
    ⟨0,left_mem_Icc.mpr zero_le_one,P.speed t ht 0 (left_mem_Icc.mpr zero_le_one)⟩
  simpa [L] using hh

theorem length_deriv (ht : t < 0) : HasDerivAt P.L (-P.energy t) t := by
  unfold L energy
  rw [← intervalIntegral.integral_neg]
  exact derivative_integral P.cv (((P.ck.pow 2).mul P.cv).neg) P.length_eq ht

theorem total_deriv (ht : t < 0) : HasDerivAt P.K (P.K t) t := by
  have hd : ∀ s < 0, ∀ x ∈ J, HasDerivAt (fun r => P.k r x * P.v r x)
      (P.du s x + P.k s x * P.v s x) s := by
    intro s hs x hx
    convert (P.curvature_eq s hs x hx).mul (P.length_eq s hs x hx) using 1
    field_simp [(P.speed s hs x hx).ne']
    ring
  have hh := derivative_integral (f := fun s x => P.k s x * P.v s x)
    (g := fun s x => P.du s x + P.k s x * P.v s x) (P.ck.mul P.cv)
    (P.cu.add (P.ck.mul P.cv)) hd ht
  have hdu : IntervalIntegrable (P.du t) volume 0 1 := (slice P.cu ht).intervalIntegrable_of_Icc zero_le_one
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := P.u t) (f' := P.du t) (fun x hx => P.spatial t ht x
      (by rwa [uIcc_of_le zero_le_one] at hx)) hdu
  rw [intervalIntegral.integral_add (g := fun x => P.k t x * P.v t x) hdu
    (((slice P.ck ht).mul (slice P.cv ht)).intervalIntegrable_of_Icc zero_le_one),
    hu, P.periodic _ ht, sub_self, zero_add] at hh
  exact hh


/-- The nonnegative remainder in the Cauchy–Schwarz inequality. -/
theorem variance (ht : t < 0) :
    (∫ x in (0 : ℝ)..1, (P.L t * P.k t x - P.K t)^2 * P.v t x) =
    P.L t * (P.L t * P.energy t - P.K t ^ 2) := by
  let L := P.L t
  let K := P.K t
  let V := P.v t
  let k := P.k t
  have hp : (fun x => (L * k x - K)^2 * V x) =
      fun x => L^2 * (k x ^ 2 * V x) - (2*L*K) * (k x * V x) + K^2 * V x := by
    funext x
    ring
  have iV : IntervalIntegrable V volume 0 1 := (slice P.cv ht).intervalIntegrable_of_Icc zero_le_one
  have iK : IntervalIntegrable (fun x => k x * V x) volume 0 1 :=
    ((slice P.ck ht).mul (slice P.cv ht)).intervalIntegrable_of_Icc zero_le_one
  have iE : IntervalIntegrable (fun x => k x ^ 2 * V x) volume 0 1 :=
    (((slice P.ck ht).pow 2).mul (slice P.cv ht)).intervalIntegrable_of_Icc zero_le_one
  change (∫ x in (0 : ℝ)..1, (L * k x - K)^2 * V x) = _
  rw [hp, intervalIntegral.integral_add
    ((iE.const_mul _).sub (iK.const_mul _)) (iV.const_mul _),
    intervalIntegral.integral_sub (iE.const_mul _) (iK.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  change L^2 * P.energy t - (2*L*K)*K + K^2 * L = L * (L * P.energy t - K^2)
  ring

theorem schwarz (ht : t < 0) : P.K t ^ 2 ≤ P.L t * P.energy t := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (P.length_pos ht)
  rw [← P.variance ht]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (sq_nonneg _) (P.speed _ ht x hx).le

theorem schwarz_eq (ht : t < 0) (he : P.K t ^ 2 = P.L t * P.energy t)
    (x : ℝ) (hx : x ∈ J) : P.k t x = P.K t / P.L t := by
  apply (eq_div_iff (P.length_pos ht).ne').mpr
  rw [mul_comm]
  by_contra h
  have hpos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) (g := fun z => (P.L t * P.k t z - P.K t)^2 * P.v t z)
    zero_lt_one continuousOn_const
    ((((continuousOn_const.mul (slice P.ck ht)).sub continuousOn_const).pow 2).mul (slice P.cv ht))
    (fun z hz => mul_nonneg (sq_nonneg _) (P.speed _ ht z (Ioc_subset_Icc_self hz)).le)
    ⟨x,hx,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (P.speed _ ht _ hx)⟩
  simp [P.variance ht, he] at hpos

theorem q_deriv (ht : t < 0) :
    HasDerivAt P.q (2 * (P.K t ^ 2 - P.L t * P.energy t)) t := by
  convert ((P.total_deriv ht).pow 2).add ((P.length_deriv ht).pow 2) using 1
  · rfl
  norm_num
  ring

theorem q_antitone : AntitoneOn P.q (Iio 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iio 0)
    (fun s hs => (P.q_deriv hs).continuousAt.continuousWithinAt)
    (f' := fun s => 2 * (P.K s ^ 2 - P.L s * P.energy s))
    (fun s hs => (P.q_deriv (interior_subset hs)).hasDerivWithinAt) ?_
  exact fun s hs => mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr (P.schwarz (interior_subset hs)))

/-- The total curvature tends to zero at the backwards endpoint.
This proves the input quoted from [10, Lemma 4.1] by integrating its ODE. -/
theorem total_limit : Tendsto P.K atBot (𝓝 0) := by
  let f := fun t => P.K t * Real.exp (-t)
  have he : ∀ s ∈ Iio (0 : ℝ), HasDerivAt f 0 s := by
    intro s hs
    convert (P.total_deriv hs).mul ((hasDerivAt_id' s).neg.exp) using 1
    ring
  have hconst : ∀ s < 0, f s = f (-1) := by
    intro s hs
    refine isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio _).isPreconnected
      (fun z hz => (he z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (he z hz).deriv) hs (show (-1 : ℝ) < 0 by norm_num)
  have hlim := Real.tendsto_exp_atBot.const_mul (f (-1))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with s hs
  rw [← hconst _ hs]
  simp [f,Real.exp_neg, (Real.exp_pos _).ne']

end Flow


/-- A geodesic polar parametrization of a slice about an interior pole
whose closed hemisphere contains the curve. The tangent makes angle a
with the azimuthal unit vector, measured towards the radial direction.
The last identity is the geodesic curvature formula in this frame. -/
structure Polar (P : Flow) (t : ℝ) where
  r : ℝ → ℝ
  θ : ℝ → ℝ
  ω : ℝ → ℝ
  a : ℝ → ℝ
  hemisphere : ∀ x ∈ J, 0 ≤ cos (r x)
  radial : ∀ x ∈ J, 0 ≤ sin (r x)
  graph : ∀ x ∈ J, 0 ≤ cos (a x)
  closed_r : r 1 = r 0
  closed_a : a 1 = a 0
  turn : θ 1 = θ 0 + 2 * π
  dr : ∀ x ∈ J, HasDerivAt r (P.v t x * sin (a x)) x
  dθ : ∀ x ∈ J, HasDerivAt θ (ω x) x
  cω : Continuous ω
  cr : Continuous r
  ca : Continuous a
  cv : Continuous (P.v t)
  tangent : ∀ x ∈ J, ω x * sin (r x) = P.v t x * cos (a x)
  da : ∀ x ∈ J, HasDerivAt a (cos (r x) * ω x - P.k t x * P.v t x) x

private def shift (r a : ℝ) : ℝ :=
  -2 * arctan ((cos r / (1 + sin r)) * (sin a / (1 + cos a)))

private theorem shift_deriv {r a : ℝ → ℝ} {x R A : ℝ}
    (hr : HasDerivAt r R x) (ha : HasDerivAt a A x)
    (hs : 0 ≤ sin (r x)) (hc : 0 ≤ cos (a x)) :
    HasDerivAt (fun z => shift (r z) (a z))
      ((R * sin (a x) - A * cos (r x)) / (1 + sin (r x) * cos (a x))) x := by
  have hp : 0 < 1 + sin (r x) := by linarith
  have hq : 0 < 1 + cos (a x) := by linarith
  have hd : 0 < 1 + sin (r x) * cos (a x) := by positivity
  have h1 : HasDerivAt (fun z => cos (r z) / (1 + sin (r z))) (-R / (1 + sin (r x))) x := by
    convert hr.cos.div (hr.sin.const_add 1) hp.ne' using 1
    field_simp
    linear_combination R * Real.sin_sq_add_cos_sq (r x)
  have h2 : HasDerivAt (fun z => sin (a z) / (1 + cos (a z))) (A / (1 + cos (a x))) x := by
    convert ha.sin.div (ha.cos.const_add 1) hq.ne' using 1
    field_simp
    linear_combination -A * Real.sin_sq_add_cos_sq (a x)
  have h3 : 1 + ((cos (r x) / (1 + sin (r x))) * (sin (a x) / (1 + cos (a x)))) ^ 2 =
      (2 * (1 + sin (r x) * cos (a x))) / ((1 + sin (r x)) * (1 + cos (a x))) := by
    field_simp
    rw [Real.cos_sq', Real.sin_sq (a x)]
    ring
  convert (h1.mul h2).arctan.const_mul (-2) using 1
  · rfl
  simp only [Pi.mul_apply]
  rw [h3]
  field_simp
  ring

namespace Polar

variable {P : Flow} (G : Polar P t)

include G

/-- The length of a convex closed curve in a hemisphere is at most 2π.
The correction to the angular parameter is periodic. -/
theorem length_le (ht : t < 0) : P.L t ≤ 2 * π := by
  let g := fun x => G.θ x + shift (G.r x) (G.a x)
  let d := fun x => G.ω x +
      ((P.v t x * sin (G.a x)) * sin (G.a x) -
        (cos (G.r x) * G.ω x - P.k t x * P.v t x) * cos (G.r x)) /
        (1 + sin (G.r x) * cos (G.a x))
  have hg (x) (hx : x ∈ J) : HasDerivAt g (d x) x :=
    (G.dθ _ hx).add (shift_deriv (G.dr _ hx) (G.da _ hx) (G.radial _ hx) (G.graph _ hx))
  have hd (x) (hx : x ∈ J) : P.v t x ≤ d x := by
    have hs := G.radial x hx
    have hc := G.graph x hx
    have hp : 0 < 1 + sin (G.r x) * cos (G.a x) := by positivity
    have hdiff : d x - P.v t x =
        P.k t x * P.v t x * cos (G.r x) / (1 + sin (G.r x) * cos (G.a x)) := by
      dsimp [d]
      field_simp
      linear_combination (sin (G.r x) + cos (G.a x)) * G.tangent x hx -
        G.ω x * Real.sin_sq_add_cos_sq (G.r x) + P.v t x * Real.sin_sq_add_cos_sq (G.a x)
    apply sub_nonneg.mp
    rw [hdiff]
    exact div_nonneg (mul_nonneg (mul_nonneg (P.convex t ht x hx) (P.speed t ht x hx).le)
      (G.hemisphere _ hx)) hp.le
  have hm := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := g) (g' := d) zero_le_one
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hg z (Ioo_subset_Icc_self hz)).hasDerivWithinAt)
    (slice P.cv ht).integrableOn_Icc (fun z hz => hd z (Ioo_subset_Icc_self hz))
  dsimp [g] at hm
  rw [G.turn,G.closed_a,G.closed_r] at hm
  unfold Flow.L
  linarith

end Polar


/-- Arc length comparison for a path from a point on the unit sphere to
its antipode. Here f is its scalar product with the initial point. -/
private theorem antipodes {f d v : ℝ → ℝ} (h0 : f 0 = 1) (h1 : f 1 = -1)
    (hf : ∀ x ∈ J, HasDerivAt f (d x) x)
    (hb : ∀ x ∈ J, f x ^ 2 ≤ 1) (hv : ∀ x ∈ J, 0 ≤ v x)
    (hd : ∀ x ∈ J, d x ^ 2 ≤ (1 - f x ^ 2) * v x ^ 2)
    (hc : ContinuousOn v J) : π ≤ ∫ x in (0 : ℝ)..1, v x := by
  have hh (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) :
      arccos (c * f 1) - arccos (c * f 0) ≤ ∫ x in (0 : ℝ)..1, v x := by
    let g := fun x => arccos (c * f x)
    let e := fun x => -(1 / √(1 - (c * f x) ^ 2)) * (c * d x)
    have hsq : c ^ 2 < 1 := by nlinarith
    have hu (x) (hx : x ∈ J) : (c * f x)^2 < 1 := by
      rw [mul_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) (hb x hx)) hsq
    have hg (x) (hx : x ∈ J) : HasDerivAt g (e x) x := by
      have hh := (Real.hasDerivAt_arccos (by nlinarith [hu x hx] : c * f x ≠ -1)
        (by nlinarith [hu x hx])).comp x ((hf x hx).const_mul c)
      exact hh
    have he (x) (hx : x ∈ J) : e x ≤ v x := by
      have hp := Real.sqrt_pos.mpr (sub_pos.mpr (hu x hx))
      dsimp [e]
      rw [neg_mul,one_div,inv_mul_eq_div,← neg_div,div_le_iff₀ hp]
      refine le_trans (le_abs_self _) ((sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (hv _ hx) hp.le)).mp ?_)
      rw [sq_abs, neg_sq,mul_pow,mul_pow,Real.sq_sqrt (sub_pos.mpr (hu _ hx)).le,mul_pow]
      have h := mul_le_mul_of_nonneg_left (hd x hx) (sq_nonneg c)
      linarith [mul_le_mul_of_nonneg_right hsq.le (sq_nonneg (v x))]
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := g) (g' := e)
      zero_le_one (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hg z (Ioo_subset_Icc_self hz)).hasDerivWithinAt)
      hc.integrableOn_Icc (fun z hz => he z (Ioo_subset_Icc_self hz))
  have hl : Tendsto (fun c : ℝ => arccos (c * f 1) - arccos (c * f 0)) (𝓝[<] 1) (𝓝 π) := by
    have h : Continuous (fun c : ℝ => arccos (c * f 1) - arccos (c * f 0)) := by fun_prop
    simpa [h0,h1] using (h.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c h using hh c h.1 h.2


private theorem four_squares (x y z w p q r s : ℝ) :
    (x*p + y*q + z*r + w*s)^2 ≤
    (x^2 + y^2 + z^2 + w^2) * (p^2 + q^2 + r^2 + s^2) := by
  simpa [Fin.sum_univ_succ,← add_assoc] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (![x,y,z,w] : Fin 4 → ℝ) (![p,q,r,s] : Fin 4 → ℝ)

/-- The scalar product with the initial unit vector and its derivative
along a unit-sphere path in four dimensions. -/
private theorem projection_estimate {A B x y z w p q r s V : ℝ}
    (h1 : A^2+B^2=1) (h2 : x^2+y^2+z^2+w^2=1)
    (h3 : x*p+y*q+z*r+w*s=0) (h4 : p^2+q^2+r^2+s^2=V^2) :
    (A*x+B*z)^2 ≤ 1 ∧ (A*p+B*r)^2 ≤ (1-(A*x+B*z)^2) * V^2 := by
  let c := A*x+B*z
  have hh := four_squares (A-c*x) (-c*y) (B-c*z) (-c*w) p q r s
  have he : (A-c*x)*p + -c*y*q + (B-c*z)*r + -c*w*s = A*p + B*r := by
    linear_combination -c * h3
  have hu : (A-c*x)^2 + (-c*y)^2 + (B-c*z)^2 + (-c*w)^2 = 1 - c^2 := by
    unfold c
    linear_combination h1 + (A*x+B*z)^2 * h2
  rw [he,hu,h4] at hh
  exact ⟨sub_nonneg.mp (hu ▸ by positivity : 0 ≤ 1 - c^2), hh⟩

private theorem rotating_pair (u v a b : ℝ) :
    (u*cos a)^2 + (u*sin a)^2 = u^2 ∧
    (u*cos a)*(v*cos a + u*(-sin a*b)) + (u*sin a)*(v*sin a + u*(cos a*b)) = u*v ∧
    (v*cos a + u*(-sin a*b))^2 + (v*sin a + u*(cos a*b))^2 = v^2 + u^2*b^2 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination u^2 * Real.sin_sq_add_cos_sq a
  · linear_combination u*v * Real.sin_sq_add_cos_sq a
  · linear_combination (v^2+u^2*b^2) * Real.sin_sq_add_cos_sq a

private theorem lift_estimate {A B r R a b u v V : ℝ} (h1 : A^2+B^2=1)
    (h2 : R^2 + (cos r)^2*u^2 + (sin r)^2*v^2 = V^2) :
    (A*(cos r*cos a) + B*(sin r*cos b))^2 ≤ 1 ∧
    (A*((-sin r*R)*cos a + cos r*(-sin a*u)) +
      B*((cos r*R)*cos b + sin r*(-sin b*v)))^2 ≤
        (1 - (A*(cos r*cos a) + B*(sin r*cos b))^2)*V^2 := by
  obtain ⟨hn₁,ho₁,hs₁⟩ := rotating_pair (cos r) (-sin r*R) a u
  obtain ⟨hn₂,ho₂,hs₂⟩ := rotating_pair (sin r) (cos r*R) b v
  refine projection_estimate (y := cos r * sin a) (w := sin r * sin b)
    (q := (-sin r*R)*sin a + cos r*(cos a*u)) (s := (cos r*R)*sin b + sin r*(cos b*v))
    h1 ?_ ?_ ?_
  · rw [add_assoc (_+_),hn₁,hn₂,Real.cos_sq_add_sin_sq]
  · rw [add_assoc (_+_),ho₁,ho₂]; ring
  · rw [add_assoc (_+_),hs₁,hs₂]
    linear_combination h2 + R^2 * Real.sin_sq_add_cos_sq r

/-- Speed of the lifted path after a rotation by the primitive of
the difference between the connection form and constant mean curvature. -/
private theorem lift_speed {ρ ω v a m : ℝ} (h : ω * sin ρ = v * cos a) :
    (v*sin a/2)^2 +
      cos (ρ/2)^2 * ((cos ρ * ω - m*v)/2 - ω/2)^2 +
      sin (ρ/2)^2 * ((cos ρ * ω - m*v)/2 + ω/2)^2 =
       (√(1+m^2)/2 * v)^2 := by
  have hcos : cos (ρ/2)^2 = (1 + cos ρ)/2 := by
    have hh := Real.cos_two_mul (ρ/2)
    rw [show 2*(ρ/2) = ρ by ring] at hh
    linarith
  have hsin : sin (ρ/2)^2 = (1 - cos ρ)/2 := by
    linarith [Real.sin_sq_add_cos_sq (ρ/2)]
  have hs : (ω * sin ρ)^2 = (v * cos a)^2 := congrArg (· ^ 2) h
  rw [hcos,hsin,mul_pow,div_pow (√(1+m^2)),Real.sq_sqrt (by positivity)]
  linear_combination (v^2 / 4) * Real.sin_sq_add_cos_sq a -
    (ω^2 / 4) * Real.sin_sq_add_cos_sq ρ + hs / 4


namespace Polar

variable {P : Flow} (G : Polar P t)
include G

/-- Gauss–Bonnet in polar coordinates, by integrating the tangent angle. -/
theorem total_polar (ht : t < 0) :
    (∫ x in (0 : ℝ)..1, cos (G.r x) * G.ω x) = P.K t := by
  have hc : Continuous (fun x => cos (G.r x) * G.ω x) := (Real.continuous_cos.comp G.cr).mul G.cω
  have hk : IntervalIntegrable (fun x => P.k t x * P.v t x) volume 0 1 :=
    ((slice P.ck ht).mul (slice P.cv ht)).intervalIntegrable_of_Icc zero_le_one
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G.a) (f' := fun x => cos (G.r x) * G.ω x - P.k t x * P.v t x)
    (fun x hx => G.da x (by rwa [uIcc_of_le zero_le_one] at hx))
    ((hc.intervalIntegrable _ _).sub hk)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) hk,
    G.closed_a,sub_self] at hh
  exact sub_eq_zero.mp hh

/-- Spherical isoperimetry in the form needed for q. The Hopf lift with the
chosen phase ends at its antipode and has speed proportional to v. -/
theorem isoperimetric (ht : t < 0) : 4 * π ^ 2 ≤ P.q t := by
  let m := P.K t / P.L t
  let D := fun x => cos (G.r x) * G.ω x - m * P.v t x
  let b := fun x => (∫ y in (0 : ℝ)..x, D y) / 2
  have hD : Continuous D := ((Real.continuous_cos.comp G.cr).mul G.cω).sub (continuous_const.mul G.cv)
  have db (x : ℝ) : HasDerivAt b (D x / 2) x :=
    (intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 x)
      (hD.stronglyMeasurableAtFilter _ _) hD.continuousAt).div_const 2
  have hb : b 1 = 0 := by
    have hc : Continuous (fun x => cos (G.r x) * G.ω x) := (Real.continuous_cos.comp G.cr).mul G.cω
    dsimp [b,D]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      ((G.cv.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, G.total_polar ht]
    change (P.K t - P.K t / P.L t * P.L t) / 2 = 0
    rw [div_mul_cancel₀ _ (P.length_pos ht).ne',sub_self,zero_div]
  let r := fun x => G.r x / 2
  let θ := fun x => (G.θ x - G.θ 0) / 2
  let R := fun x => P.v t x * sin (G.a x) / 2
  let A := cos (r 0)
  let B := sin (r 0)
  let f := fun x => A * (cos (r x) * cos (b x - θ x)) + B * (sin (r x) * cos (b x + θ x))
  let d := fun x =>
    A * ((-sin (r x) * R x) * cos (b x - θ x) +
      cos (r x) * (-sin (b x - θ x) * (D x / 2 - G.ω x / 2))) +
    B * ((cos (r x) * R x) * cos (b x + θ x) +
      sin (r x) * (-sin (b x + θ x) * (D x / 2 + G.ω x / 2)))
  have h0 : f 0 = 1 := by
    simp [f,b,θ,A,B,← sq,Real.cos_sq_add_sin_sq]
  have h1 : f 1 = -1 := by
    have hθ : θ 1 = π := by dsimp [θ]; rw [G.turn]; ring
    have hr : r 1 = r 0 := by simp [r,G.closed_r]
    dsimp [f,A,B]
    rw [hb,hθ,hr,zero_add,zero_sub,Real.cos_neg,Real.cos_pi]
    linear_combination -Real.cos_sq_add_sin_sq (r 0)
  have hf (x) (hx : x ∈ J) : HasDerivAt f (d x) x := by
    have hr : HasDerivAt r (R x) x := (G.dr _ hx).div_const 2
    have hθ : HasDerivAt θ (G.ω x / 2) x := ((G.dθ _ hx).sub_const _).div_const 2
    exact ((hr.cos.mul ((db x).sub hθ).cos).const_mul A).add
      ((hr.sin.mul ((db x).add hθ).cos).const_mul B)
  let V := fun x => √(1+m^2)/2 * P.v t x
  have hs (x) (hx : x ∈ J) : f x ^ 2 ≤ 1 ∧ d x ^ 2 ≤ (1 - f x ^ 2) * V x ^ 2 :=
    lift_estimate (a := b x - θ x) (b := b x + θ x) (Real.cos_sq_add_sin_sq (r 0))
      (lift_speed (m := m) (G.tangent _ hx))
  have hlen := antipodes h0 h1 hf (fun x hx => (hs x hx).1)
    (v := V) (fun x hx => mul_nonneg (by positivity) (P.speed _ ht x hx).le)
    (fun x hx => (hs x hx).2) (continuousOn_const.mul (slice P.cv ht))
  dsimp [V] at hlen
  rw [intervalIntegral.integral_const_mul] at hlen
  change π ≤ √(1+m^2)/2 * P.L t at hlen
  have hsq := pow_le_pow_left₀ Real.pi_pos.le hlen 2
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)] at hsq
  have hsimp : (1 + m^2) / 2^2 * P.L t ^ 2 = P.q t / 4 := by
    unfold Flow.q m
    field_simp [(P.length_pos ht).ne']
    ring
  linarith

end Polar


namespace Flow

variable (P : Flow)

/-- In the backwards limit the q-functional tends to 4π². -/
theorem q_limit (pol : ∀ s < 0, Nonempty (Polar P s)) :
    Tendsto P.q atBot (𝓝 (4 * π ^ 2)) := by
  have hh : Tendsto (fun s => P.K s ^ 2 + 4 * π ^ 2) atBot (𝓝 (4 * π ^ 2)) := by
    simpa using (P.total_limit.pow 2).add_const (4 * π ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_lt_atBot 0] with s hs using (pol s hs).some.isoperimetric hs
  · filter_upwards [eventually_lt_atBot 0] with s hs
    have hu := pow_le_pow_left₀ (P.length_pos hs).le ((pol s hs).some.length_le hs) 2
    unfold q
    linarith

theorem q_eq (pol : ∀ s < 0, Nonempty (Polar P s)) (ht : t < 0) : P.q t = 4 * π ^ 2 := by
  refine le_antisymm (ge_of_tendsto (P.q_limit pol) ?_) ((pol t ht).some.isoperimetric ht)
  filter_upwards [eventually_lt_atBot t] with s hs
  exact P.q_antitone (hs.trans ht) ht hs.le

/-- Equality in the spherical isoperimetric inequality at a single slice
forces constant geodesic curvature. For the equality case of [23] we may
use the given curve shortening flow as a variation through the slice.
The first variation of q vanishes at its minimum, so equality holds in
the Cauchy–Schwarz inequality. This argument uses only neighboring slices. -/
theorem isoperimetric_equality (ht : t < 0)
    (pol : ∀ᶠ s in 𝓝 t, Nonempty (Polar P s))
    (he : P.q t = 4 * π ^ 2) (x : ℝ) (hx : x ∈ J) : P.k t x = P.K t / P.L t := by
  have hmin : IsLocalMin P.q t := by
    filter_upwards [pol,gt_mem_nhds ht] with s hs hs'
    exact he.le.trans (hs.some.isoperimetric hs')
  have hz := hmin.hasDerivAt_eq_zero (P.q_deriv ht)
  exact P.schwarz_eq ht (by linarith) x hx

/-- Apply the equality case at each negative time. -/
theorem constant_curvature (pol : ∀ s < 0, Nonempty (Polar P s))
    (ht : t < 0) (x : ℝ) (hx : x ∈ J) : P.k t x = P.K t / P.L t :=
  P.isoperimetric_equality ht
    ((gt_mem_nhds ht : ∀ᶠ s in 𝓝 t, s < 0).mono pol)
    (P.q_eq pol ht) x hx

end Flow


open scoped RealInnerProductSpace

/-- Theorem 4.4 for a convex ancient curve-shortening solution written in
material coordinates, with a geodesic polar chart for each slice. The
inward unit normal evolves along a slice by the Frenet equation. -/
theorem theorem_4_4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Flow) (pol : ∀ s < 0, Nonempty (Polar P s)) (ht : t < 0)
    {X N T : ℝ → E}
    (hclosed : ClosedBoundary (fun x : J => X x) (fun x : J => N x))
    (hX : ∀ x ∈ J, HasDerivAt X (T x) x)
    (hN : ∀ x ∈ J, HasDerivAt N (-(P.k t x) • T x) x) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c ∈ Ico (0 : ℝ) 1,
      X '' J = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c} := by
  let k := P.K t / P.L t
  let A := fun x => N x + k • X x
  have hd (x) (hx : x ∈ J) : HasDerivAt A 0 x := by
    have hh := (hN x hx).add ((hX x hx).const_smul k)
    rw [P.constant_curvature pol ht x hx, neg_smul,show P.K t / P.L t = k by rfl,
      neg_add_cancel] at hh
    exact hh
  have h0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have hc : ∀ x : J, A x = A 0 := by
    intro x
    have hh := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := A) (f' := fun _ => 0) (C := 0)
      (fun z hz => (hd z hz).hasDerivWithinAt) (fun _ _ => by simp) h0 x.property
    simpa [sub_eq_zero] using hh
  have hk : 0 ≤ k := by
    rw [show k = P.k t 0 from (P.constant_curvature pol ht _ h0).symm]
    exact P.convex _ ht _ h0
  let : Nonempty J := ⟨⟨0,h0⟩⟩
  have hh := hclosed.spherical hk (A := A 0) hc
  rw [show X '' J = Set.range (fun x : J => X x) by ext z; simp]
  exact hh

end AncientSphere.Curve

