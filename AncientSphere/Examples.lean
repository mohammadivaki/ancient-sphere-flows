module

public import Mathlib

/-!
# Non-geometric flows on the sphere

Section 7 of Bryan, Ivaki and Scheuer. We write `r` for the Euclidean radius
`tan ρ`, `v` for its angular derivative and `w` for its time derivative.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace AncientSphere.Examples

def planeLength (r v : ℝ) : ℝ := √(r ^ 2 + v ^ 2)

def sphereLength (r v : ℝ) : ℝ := √(sin (arctan r) ^ 2 + (v / (1 + r ^ 2)) ^ 2)

def support (r v : ℝ) : ℝ := r ^ 2 / planeLength r v

def ratio (r v : ℝ) : ℝ := planeLength r v / (√(1 + r ^ 2) * sphereLength r v)

def sphereCurvature (r v k : ℝ) : ℝ := ratio r v ^ 3 * k

/-- Equation (7.1) in the coordinates `r = tan ρ`. -/
def Eq71 (r v w κ : ℝ) : Prop :=
  w / (1 + r ^ 2) = -κ * sphereLength r v / sin (arctan r) *
    (sphereLength r v ^ 2 / planeLength r v ^ 2)

/-- Equation (7.2). Its time derivative acts on `tan ρ`. -/
def Eq72 (r v w κ : ℝ) : Prop :=
  w = -(κ ^ (1 / 3 : ℝ)) * sphereLength r v / sin (arctan r)

variable {r v w k : ℝ}

lemma plane_pos (hr : 0 < r) (v : ℝ) : 0 < planeLength r v := by
  unfold planeLength
  positivity

lemma sphere_pos (hr : 0 < r) (v : ℝ) : 0 < sphereLength r v := by
  unfold sphereLength
  rw [sin_arctan]
  positivity

lemma plane_sq (r v : ℝ) : planeLength r v ^ 2 = r ^ 2 + v ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma sphere_sq (r v : ℝ) :
    sphereLength r v ^ 2 = r ^ 2 / (1 + r ^ 2) + v ^ 2 / (1 + r ^ 2) ^ 2 := by
  unfold sphereLength
  rw [Real.sq_sqrt (by positivity), sin_arctan, div_pow, Real.sq_sqrt (by positivity), div_pow]

lemma ratio_pos (hr : 0 < r) (v : ℝ) : 0 < ratio r v :=
  div_pos (plane_pos hr v) (mul_pos (by positivity) (sphere_pos hr v))

/-- The two expressions for the curvature factor in the proof of Example 7.1. -/
theorem ratio_support (hr : 0 < r) (v : ℝ) :
    ratio r v ^ 2 = (1 + r ^ 2) / (1 + support r v ^ 2) := by
  have ha := plane_pos hr v
  have hb := sphere_pos hr v
  unfold ratio support
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  rw [sphere_sq, plane_sq]
  field_simp
  ring

theorem cubeRoot_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast_mul hx, show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
    Real.rpow_one]

/-- Pullback of planar curve shortening. -/
theorem curve_shortening (hr : 0 < r) (hw : w = -k * planeLength r v / r) :
    Eq71 r v w (sphereCurvature r v k) := by
  have ha := plane_pos hr v
  have hb := sphere_pos hr v
  have hc : 0 < √(1 + r ^ 2) := by positivity
  unfold Eq71 sphereCurvature ratio
  rw [hw, sin_arctan]
  field_simp
  simp [Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)]

/-- Pullback of the affine normal flow. -/
theorem affine_normal (hr : 0 < r) (hk : 0 ≤ k)
    (hw : w = -(k ^ (1 / 3 : ℝ)) * planeLength r v / r) :
    Eq72 r v w (sphereCurvature r v k) := by
  have hb := sphere_pos hr v
  have hc : 0 < √(1 + r ^ 2) := by positivity
  have hg := (ratio_pos hr v).le
  unfold Eq72 sphereCurvature
  rw [hw, Real.mul_rpow (pow_nonneg hg 3) hk, cubeRoot_cube hg, sin_arctan]
  unfold ratio
  field_simp

/-- The inverse gnomonic change of the radius in both space and time. -/
theorem change_radius {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) :
    HasDerivAt (fun x => arctan (f x)) (d / (1 + f a ^ 2)) a ∧
    HasDerivAt (fun x => tan (arctan (f x))) d a := by
  exact ⟨h.arctan.congr_deriv (by ring), by simpa only [tan_arctan]⟩


def planeCurvature (r v a : ℝ) : ℝ :=
  (r ^ 2 + 2 * v ^ 2 - r * a) / planeLength r v ^ 3

/-- Curvature in spherical polar coordinates. -/
def polarCurvature (ρ ρ₁ ρ₂ : ℝ) : ℝ :=
  (-ρ₂ * sin ρ + 2 * ρ₁ ^ 2 * cos ρ + cos ρ * sin ρ ^ 2) /
    (√(sin ρ ^ 2 + ρ₁ ^ 2)) ^ 3

/-- Substitution of `ρ = arctan r` in the polar curvature formula. -/
theorem curvature_transfer (hr : 0 < r) (v a : ℝ) :
    polarCurvature (arctan r) (v / (1 + r ^ 2))
      (a / (1 + r ^ 2) - 2 * r * (v / (1 + r ^ 2)) ^ 2) =
    sphereCurvature r v (planeCurvature r v a) := by
  have ha := plane_pos hr v
  have hb := sphere_pos hr v
  have hc : 0 < √(1 + r ^ 2) := by positivity
  unfold polarCurvature sphereCurvature ratio planeCurvature
  rw [← show sphereLength r v = √(sin (arctan r) ^ 2 + (v / (1 + r ^ 2)) ^ 2) from rfl]
  rw [sin_arctan, cos_arctan]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- The second angular derivative after the change of radius. -/
theorem change_acceleration {f : ℝ → ℝ} {a d e : ℝ}
    (h : HasDerivAt f d a) (h' : HasDerivAt (deriv f) e a)
    (hf : ∀ᶠ u in 𝓝 a, DifferentiableAt ℝ f u) :
    HasDerivAt (deriv (fun u => arctan (f u)))
      (e / (1 + f a ^ 2) - 2 * f a * (d / (1 + f a ^ 2)) ^ 2) a := by
  have hh := h'.div ((h.pow 2).const_add (1 : ℝ)) (by simp only [Pi.pow_apply]; positivity)
  apply (hh.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [hf] with u hu
    exact (change_radius hu.hasDerivAt).1.deriv
  simp only [Pi.pow_apply, h.deriv]
  field_simp
  ring

/-- Plane curves represented by a level set `F(t,x,y)=0` with diagonal spatial Hessian. -/
abbrev Level := ℝ → ℝ → ℝ → ℝ

def polarLevel (F : Level) (u : (ℝ × ℝ) × ℝ) : ℝ :=
  F u.1.1 (u.2 * cos u.1.2) (u.2 * sin u.1.2)

/-- First derivatives of a defining function along arbitrary paths. -/
def First (F : Level) (t x y τ p q : ℝ) : Prop :=
  ∀ (T X Y : ℝ → ℝ) (u i j l : ℝ), T u = t → X u = x → Y u = y →
    HasDerivAt T i u → HasDerivAt X j u → HasDerivAt Y l u →
    HasDerivAt (fun z => F (T z) (X z) (Y z)) (τ * i + p * j + q * l) u

/-- Second spatial derivatives along arbitrary smooth paths. -/
def Second (F : Level) (t x y p q A B : ℝ) : Prop :=
  ∀ (X Y : ℝ → ℝ) (u i j l m : ℝ), X u = x → Y u = y →
    (∀ᶠ z in 𝓝 u, DifferentiableAt ℝ X z) → (∀ᶠ z in 𝓝 u, DifferentiableAt ℝ Y z) →
    HasDerivAt X i u → HasDerivAt Y j u → HasDerivAt (deriv X) l u →
    HasDerivAt (deriv Y) m u →
    HasDerivAt (deriv (fun z => F t (X z) (Y z)))
      (A * i ^ 2 + B * j ^ 2 + p * l + q * m) u

private lemma invertible_real (g : ℝ →L[ℝ] ℝ) (hg : g 1 ≠ 0) : g.IsInvertible := by
  have he (z : ℝ) : g z = z * g 1 := by
    simpa using g.map_smul z 1
  have hi : Function.Injective g := fun x y h => mul_right_cancel₀ hg (by rwa [← he, ← he])
  have hs : Function.Surjective g := fun y => ⟨y / g 1, by rw [he, div_mul_cancel₀ y hg]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective g (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

/-- Local smooth radial graph at a transverse level point. -/
theorem local_radius {F : Level} {t θ x y τ p q : ℝ}
    (hx : x = r * cos θ) (hy : y = r * sin θ)
    (hf : ContDiffAt ℝ ∞ (polarLevel F) ((t, θ), r))
    (h0 : F t x y = 0) (h₁ : First F t x y τ p q)
    (hd : 0 < p * cos θ + q * sin θ) :
    ∃ R : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ R (t, θ) ∧ R (t, θ) = r ∧
      ∀ᶠ z in 𝓝 (t, θ), polarLevel F (z, R z) = 0 := by
  let g := fderiv ℝ (polarLevel F) ((t, θ), r)
  have hc : (g ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have H := hf.differentiableAt (by simp)
    have h := H.hasFDerivAt.comp_hasDerivAt_of_eq r
      ((hasDerivAt_const r (t, θ)).prodMk (hasDerivAt_id' r)) rfl
    have e := h₁ (fun _ => t) (fun u => u * cos θ) (fun u => u * sin θ)
      r 0 _ _ rfl hx.symm hy.symm (hasDerivAt_const _ _)
      ((hasDerivAt_id' r).mul_const _) ((hasDerivAt_id' r).mul_const _)
    have E : g (0, 1) = τ * 0 + p * (1 * cos θ) + q * (1 * sin θ) := h.unique e
    apply invertible_real
    change g (0, 1) ≠ 0
    simpa only [E, mul_zero, zero_add, one_mul] using ne_of_gt hd
  refine ⟨hf.implicitFunction (by simp) hc, hf.contDiffAt_implicitFunction _ _,
    hf.implicitFunction_apply_self _ _, ?_⟩
  filter_upwards [hf.eventually_apply_implicitFunction (by simp) hc] with z hz
  exact hz.trans (by simpa only [hx, hy, polarLevel] using h0)


def gradLength (p q : ℝ) : ℝ := √(p ^ 2 + q ^ 2)

def levelCurvature (p q A B : ℝ) : ℝ :=
  (A * q ^ 2 + B * p ^ 2) / gradLength p q ^ 3

def levelSphereCurvature (x y p q A B : ℝ) : ℝ :=
  √((1 + (x ^ 2 + y ^ 2)) / (1 + ((p * x + q * y) / gradLength p q) ^ 2)) ^ 3 *
    levelCurvature p q A B

private lemma level_formula {c s a p q A B τ : ℝ} (hr : 0 < r)
    (hu : s ^ 2 + c ^ 2 = 1) (hd : 0 < p * c + q * s)
    (hθ : p * (v * c - r * s) + q * (v * s + r * c) = 0)
    (ht : τ + p * (w * c) + q * (w * s) = 0)
    (h₂ : A * (v * c - r * s) ^ 2 + B * (v * s + r * c) ^ 2 +
      p * ((a - r) * c - 2 * v * s) + q * ((a - r) * s + 2 * v * c) = 0) :
    planeCurvature r v a = levelCurvature p q A B ∧
    sphereCurvature r v (planeCurvature r v a) =
      levelSphereCurvature (r * c) (r * s) p q A B ∧
    w = -(τ / gradLength p q) * planeLength r v / r := by
  let D := p * c + q * s
  change 0 < D at hd
  have hpq : 0 < gradLength p q := by
    unfold gradLength
    apply Real.sqrt_pos.mpr
    by_contra! h
    have hp : p = 0 := by nlinarith [sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p]
    simp [D, hp, hq] at hd
  have hi : (v * c - r * s) * D = -r * q := by
    unfold D
    linear_combination c * hθ - r * q * hu
  have hj : (v * s + r * c) * D = r * p := by
    unfold D
    linear_combination s * hθ + r * p * hu
  have hL : planeLength r v = r * gradLength p q / D := by
    unfold planeLength
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, mul_pow]
    unfold gradLength
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    calc
      _ = ((v * c - r * s) * D) ^ 2 + ((v * s + r * c) * D) ^ 2 := by
          linear_combination -(r ^ 2 + v ^ 2) * D ^ 2 * hu
      _ = _ := by rw [hi, hj]; ring
  have hN : (r ^ 2 + 2 * v ^ 2 - r * a) * D ^ 3 = r ^ 3 * (A * q ^ 2 + B * p ^ 2) := by
    calc
      _ = r * (A * ((v * c - r * s) * D) ^ 2 + B * ((v * s + r * c) * D) ^ 2) := by
        unfold D
        linear_combination (p * c + q * s) ^ 2 * (2 * v * hθ - r * h₂)
      _ = _ := by rw [hi, hj]; ring
  have hK : planeCurvature r v a = levelCurvature p q A B := by
    unfold planeCurvature levelCurvature
    rw [hL]
    field_simp
    exact hN
  refine ⟨hK, ?_, ?_⟩
  · have hs : support r v = (p * (r * c) + q * (r * s)) / gradLength p q := by
      unfold support
      rw [hL]
      field_simp
      unfold D
      ring
    have hr₂ : (r * c) ^ 2 + (r * s) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * hu
    unfold sphereCurvature levelSphereCurvature
    rw [hK, hr₂, ← hs, ← ratio_support hr v, Real.sqrt_sq (ratio_pos hr v).le]
  · rw [hL]
    field_simp
    unfold D
    linear_combination ht

/-- Spherical curvature computed on the graph of the polar radius. -/
def graphCurvature (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  polarCurvature (arctan (f θ)) (deriv (fun u => arctan (f u)) θ)
    (deriv (deriv (fun u => arctan (f u))) θ)

private lemma coords {f : ℝ → ℝ} {a θ : ℝ} (h : f θ = r)
    (hd : HasDerivAt f v θ) (ha : HasDerivAt (deriv f) a θ)
    (hf : ∀ᶠ u in 𝓝 θ, DifferentiableAt ℝ f u) :
    HasDerivAt (fun u => f u * cos u) (v * cos θ - r * sin θ) θ ∧
    HasDerivAt (fun u => f u * sin u) (v * sin θ + r * cos θ) θ ∧
    HasDerivAt (deriv (fun u => f u * cos u)) ((a - r) * cos θ - 2 * v * sin θ) θ ∧
    HasDerivAt (deriv (fun u => f u * sin u)) ((a - r) * sin θ + 2 * v * cos θ) θ := by
  refine ⟨(hd.fun_mul (hasDerivAt_cos θ)).congr_deriv (by rw [h]; ring),
    (hd.fun_mul (hasDerivAt_sin θ)).congr_deriv (by rw [h]), ?_, ?_⟩
  · have d := (ha.fun_mul (hasDerivAt_cos θ)).sub (hd.fun_mul (hasDerivAt_sin θ))
    apply (d.congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [hf] with u hu
      simpa only [Pi.sub_apply, sub_eq_add_neg, mul_neg] using (hu.hasDerivAt.fun_mul (hasDerivAt_cos u)).deriv
    rw [h, hd.deriv]
    ring
  · have d := (ha.fun_mul (hasDerivAt_sin θ)).add (hd.fun_mul (hasDerivAt_cos θ))
    apply (d.congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [hf] with u hu
      exact (hu.hasDerivAt.fun_mul (hasDerivAt_sin u)).deriv
    rw [h, hd.deriv]
    ring


abbrev Radius := ℝ × ℝ → ℝ
abbrev Equation := ℝ → ℝ → ℝ → ℝ → Prop

def SolvesAt (E : Equation) (R : Radius) (t θ : ℝ) : Prop :=
  E (R (t, θ)) (deriv (fun u => R (t, u)) θ) (deriv (fun u => R (u, θ)) t)
    (graphCurvature (fun u => R (t, u)) θ)

/-- Differentiating the level equation twice in angle and once in time recovers
the polar curvature and evolution. -/
theorem level_to_polar {F : Level} {E : Equation} {R : Radius}
    {t θ x y τ p q A B : ℝ}
    (hx : x = r * cos θ) (hy : y = r * sin θ)
    (hr : 0 < r) (hd : 0 < p * cos θ + q * sin θ)
    (h₁ : First F t x y τ p q) (h₂ : Second F t x y p q A B)
    (hR : ContDiffAt ℝ ∞ R (t, θ)) (h : R (t, θ) = r)
    (h0 : ∀ᶠ z in 𝓝 (t, θ), polarLevel F (z, R z) = 0)
    (hE : ∀ v w, w = -(τ / gradLength p q) * planeLength r v / r →
      E r v w (sphereCurvature r v (levelCurvature p q A B))) :
    SolvesAt E R t θ ∧
    graphCurvature (fun u => R (t, u)) θ = levelSphereCurvature x y p q A B := by
  let f := fun u => R (t, u)
  let g := fun u => R (u, θ)
  have hf : ContDiffAt ℝ ∞ f θ := hR.comp θ (contDiffAt_const.prodMk contDiffAt_id)
  have hg : ContDiffAt ℝ ∞ g t := hR.comp t (contDiffAt_id.prodMk contDiffAt_const)
  have hdf := (hf.differentiableAt (by simp)).hasDerivAt
  have hdg := (hg.differentiableAt (by simp)).hasDerivAt
  have hff : ∀ᶠ u in 𝓝 θ, DifferentiableAt ℝ f u :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hz =>
      hz.differentiableAt (by simp)
  have haf := ((hf.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hfr : f θ = r := h
  have hgr : g t = r := h
  obtain ⟨du, dz, ddu, ddz⟩ := coords hfr hdf haf hff
  have hθ : (fun u => F t (f u * cos u) (f u * sin u)) =ᶠ[𝓝 θ] fun _ => 0 :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h0
  have ht : (fun u => F u (g u * cos θ) (g u * sin θ)) =ᶠ[𝓝 t] fun _ => 0 :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h0
  have eθ := (h₁ (fun _ => t) _ _ θ _ _ _ rfl (by rw [hfr, hx]) (by rw [hfr, hy])
    (hasDerivAt_const _ _) du dz).deriv.symm.trans hθ.deriv_eq
  have et := (h₁ (fun u => u) _ _ t _ _ _ rfl (by rw [hgr, hx]) (by rw [hgr, hy])
    (hasDerivAt_id' _) (hdg.mul_const (cos θ)) (hdg.mul_const (sin θ))).deriv.symm.trans ht.deriv_eq
  have e₂ := (h₂ (fun u => f u * cos u) (fun u => f u * sin u) θ _ _ _ _ (by rw [hfr, hx]) (by rw [hfr, hy])
    (hff.mono fun u hu => hu.mul (hasDerivAt_cos u).differentiableAt)
    (hff.mono fun u hu => hu.mul (hasDerivAt_sin u).differentiableAt) du dz ddu ddz
    ).deriv.symm.trans hθ.deriv.deriv_eq
  simp only [deriv_const', mul_zero, zero_add, mul_one] at eθ et e₂
  obtain ⟨hK, hS, hW⟩ := level_formula hr (sin_sq_add_cos_sq θ) hd eθ et e₂
  have hG : graphCurvature f θ =
      sphereCurvature r (deriv f θ) (planeCurvature r (deriv f θ) (deriv (deriv f) θ)) := by
    unfold graphCurvature
    rw [(change_radius hdf).1.deriv, (change_acceleration hdf haf hff).deriv,
      hfr, curvature_transfer hr]
  constructor
  · change E (R (t, θ)) (deriv f θ) (deriv g t) (graphCurvature f θ)
    rw [h, hG, hK]
    exact hE _ _ hW
  · rw [hx, hy]
    exact hG.trans hS




def Ray (F : Level) (U : Set ℝ) (t θ r : ℝ) : Prop :=
  0 < r ∧ r * cos θ ∈ U ∧ F t (r * cos θ) (r * sin θ) = 0

def Ancient (F κ : Level) (U : Set ℝ) (E : Equation) (R : Radius) : Prop :=
  ∀ t : ℝ, t < 0 → ∀ θ : ℝ,
    Ray F U t θ (R (t, θ)) ∧ ContDiffAt ℝ ∞ R (t, θ) ∧
    SolvesAt E R t θ ∧ 0 < graphCurvature (fun u => R (t, u)) θ ∧
    graphCurvature (fun u => R (t, u)) θ =
      κ t (R (t, θ) * cos θ) (R (t, θ) * sin θ)

/-- Smoothness and the evolution equation at every angle and every negative time,
using the unique intersection of each ray with the planar curve. -/
theorem ancient_of_level {F κ : Level} {U : Set ℝ} {E : Equation}
    (ho : IsOpen U)
    (hu : ∀ t, t < 0 → ∀ θ, ∃! r, Ray F U t θ r)
    (hs : ∀ t, t < 0 → ∀ θ r, ContDiffAt ℝ ∞ (polarLevel F) ((t, θ), r))
    (hjets : ∀ t, t < 0 → ∀ x ∈ U, ∀ y, F t x y = 0 →
      ∃ τ p q A B, First F t x y τ p q ∧ Second F t x y p q A B ∧
        0 < p * x + q * y ∧
        0 < κ t x y ∧ κ t x y = levelSphereCurvature x y p q A B ∧
        ∀ r, 0 < r → ∀ v w, w = -(τ / gradLength p q) * planeLength r v / r →
          E r v w (sphereCurvature r v (levelCurvature p q A B))) :
    ∃ R : Radius, Ancient F κ U E R := by
  let R : Radius := fun z => if ht : z.1 < 0 then (hu z.1 ht z.2).exists.choose else 0
  have hR (t : ℝ) (ht : t < 0) (θ : ℝ) : Ray F U t θ (R (t, θ)) := by
    simpa only [R, dite_eq_left ht] using (hu t ht θ).exists.choose_spec
  refine ⟨R, fun t ht θ => ?_⟩
  let r := R (t, θ)
  obtain ⟨hr, hU, hF⟩ := hR t ht θ
  obtain ⟨τ, p, q, A, B, h₁, h₂, hd, hk, hκ, hE⟩ := hjets t ht _ hU _ hF
  have hd' : 0 < p * cos θ + q * sin θ := by
    apply pos_of_mul_pos_right _ hr.le
    convert! hd using 1
    ring
  obtain ⟨S, hS, hSr, he⟩ := local_radius rfl rfl (hs t ht θ r) hF h₁ hd'
  have eq : R =ᶠ[𝓝 (t, θ)] S := by
    have hc : ContinuousAt (fun z => S z * cos z.2) (t, θ) := by
      exact hS.continuousAt.mul (Real.continuous_cos.comp continuous_snd).continuousAt
    have hpos := hS.continuousAt.eventually (lt_mem_nhds (show 0 < S (t, θ) by rwa [hSr]))
    have hneg : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, θ), z.1 < 0 :=
      continuousAt_fst.eventually (gt_mem_nhds ht)
    have hdom := hc.eventually (ho.mem_nhds (by simpa only [hSr] using hU))
    filter_upwards [hpos, hneg, hdom, he] with z hp hn hD hz
    exact (hu z.1 hn z.2).unique (hR z.1 hn z.2) ⟨hp, hD, hz⟩
  have hh : ContDiffAt ℝ ∞ R (t, θ) := hS.congr_of_eventuallyEq eq
  have h0 : ∀ᶠ z in 𝓝 (t, θ), polarLevel F (z, R z) = 0 := by
    filter_upwards [eq, he] with z hz hS0
    rwa [hz]
  obtain ⟨hsolve, hcurv⟩ :=
    level_to_polar rfl rfl hr hd' h₁ h₂ hh rfl h0 (hE _ hr)
  exact ⟨hR t ht θ, hh, hsolve, by rw [hcurv, ← hκ]; exact hk, hcurv.trans hκ.symm⟩

end AncientSphere.Examples

