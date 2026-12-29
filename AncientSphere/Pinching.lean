module

public import AncientSphere.Maximum

/-!
# Pinching for homogeneous speeds

Bryan, Ivaki and Scheuer, *On the classification of ancient solutions to
curvature flows on the sphere*, §4, Theorem 4.1.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped BigOperators

namespace AncientSphere.Pinching

variable {n : ℕ} {σ : ℝ} {F : (Fin n → ℝ) → ℝ}

/-- The two cases use the sign +1 for convex speeds and −1 for concave ones. -/
structure NormalizedSpeed (σ : ℝ) (F : (Fin n → ℝ) → ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  positive : ∀ k, (∀ i, 0 < k i) → 0 < F k
  one : F 1 = n
  homogeneous : ∀ k, (∀ i, 0 < k i) → ∀ r : ℝ, 0 < r → F (r • k) = r * F k
  symmetric : ∀ k, (∀ i, 0 < k i) → ∀ e : Equiv.Perm (Fin n), F (k ∘ e) = F k
  convex : ConvexOn ℝ {k | ∀ i, 0 < k i} (fun k => σ * F k)

namespace NormalizedSpeed

/-- Average the cyclic permutations of the curvature vector to obtain
the comparison of the speed with the mean curvature used in (4.1). -/
theorem mean [NeZero n] (H : NormalizedSpeed σ F) (k : Fin n → ℝ) (hk : ∀ i, 0 < k i) :
    σ * (∑ i, k i) ≤ σ * F k := by
  let p : Fin n → (Fin n → ℝ) := fun j => k ∘ Equiv.addRight j
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsum : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [hn.ne']
  have hmean : ∑ j : Fin n, (n : ℝ)⁻¹ • p j = ((n : ℝ)⁻¹ * ∑ i, k i) • (1 : Fin n → ℝ) := by
    ext i
    simp only [Finset.sum_apply, p, Function.comp_apply,
      Equiv.coe_addRight, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft i) k
  have h := H.convex.map_sum_le (p := p) (fun _ _ => (inv_pos.mpr hn).le) hsum
    (fun j _ i => hk _)
  have hp : 0 < (n : ℝ)⁻¹ * ∑ i, k i := mul_pos (inv_pos.mpr hn)
    (Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty)
  rw [hmean, H.homogeneous 1 (fun _ => one_pos) _ hp, H.one] at h
  have hright : ∀ j, F (p j) = F k := fun j => H.symmetric k hk (Equiv.addRight j)
  simp only [hright, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  field_simp at h
  exact h

/-- Subadditivity (superadditivity in the concave case). -/
theorem add (H : NormalizedSpeed σ F) {k l : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    (hl : ∀ i, 0 < l i) : σ * F (k+l) ≤ σ * F k + σ * F l := by
  have h := H.convex.2 (x := k) (y := l) hk hl
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [← smul_add] at h
  rw [H.homogeneous (k+l) (fun i => add_pos (hk i) (hl i)) _ (by norm_num)] at h
  simp only [smul_eq_mul] at h
  linarith

/-- The derivative in the identity direction is the trace of the
linearization in an orthonormal frame. -/
theorem trace (H : NormalizedSpeed σ F) {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {T : ℝ} (hd : HasDerivAt (fun z : ℝ => F (k + z • (1 : Fin n → ℝ))) T 0) :
    σ * T ≤ σ * n := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hd.const_mul σ)).2
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  have h := H.add hk (l := z • (1 : Fin n → ℝ)) (by simpa using fun _ : Fin n => hz)
  rw [H.homogeneous 1 (fun _ => one_pos) _ hz, H.one] at h
  simp only [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ hz]
  linarith

/-- Euler's identity in the radial direction. -/
theorem euler (H : NormalizedSpeed σ F) {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) :
    HasDerivAt (fun z : ℝ => F (k + z • k)) (F k) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const (F k)
  rw [one_mul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with z hz
  change F (k + z • k) = (1 + z) * F k
  rw [← H.homogeneous k hk (1+z) (by linarith), add_smul, one_smul]

end NormalizedSpeed


/-- Nonnegativity of the second variation along the line in the space
of Weingarten maps in the Hessian term in (2.1). -/
theorem second_variation_nonneg {f : ℝ → ℝ} {a d : ℝ} (ha : 0 < a)
    (hc : ConvexOn ℝ (Ioo (-a) a) f)
    (hd : ∀ x ∈ Ioo (-a) a, DifferentiableAt ℝ f x)
    (hd' : HasDerivAt (deriv f) d 0) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd').2
  filter_upwards [Ioo_mem_nhdsGT ha] with x hx
  have h0 : -a < (0 : ℝ) := neg_neg_of_pos ha
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hc.monotoneOn_deriv hd
    ⟨h0,ha⟩ ⟨h0.trans hx.1,hx.2⟩ hx.1.le)) (sub_nonneg.mpr hx.1.le)

/-- The one-dimensional second derivative test, applied below to parallel
extensions of the extremizing tangent direction. -/
theorem second_at_max {f : ℝ → ℝ} {d : ℝ} (h : ∀ z, f z ≤ f 0)
    (hd : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ f z)
    (hd' : HasDerivAt (deriv f) d 0) : d ≤ 0 := by
  have hmax : IsLocalMax f 0 := Eventually.of_forall h
  by_contra! hpos
  have hp : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < deriv f z ∧ DifferentiableAt ℝ f z := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hd').2.eventually
      (lt_mem_nhds hpos), self_mem_nhdsWithin, hd.filter_mono nhdsWithin_le_nhds]
      with z hz hz' hdif
    rw [slope_def_field, hmax.deriv_eq_zero, sub_zero, sub_zero] at hz
    exact ⟨by simpa using (lt_div_iff₀ (show 0 < z from hz')).mp hz,hdif⟩
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hf : DifferentiableOn ℝ f (Icc 0 c) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hz'
    · exact hd.self_of_nhds.differentiableWithinAt
    · exact (hb' ⟨hz',hz.2.trans_lt hc'⟩).2.differentiableWithinAt
  obtain ⟨r,hr,hr'⟩ := exists_deriv_eq_slope f hc hf.continuousOn (hf.mono Ioo_subset_Icc_self)
  have hrp := (hb' (show r ∈ Ioo 0 b from ⟨hr.1,hr.2.trans hc'⟩)).1
  exact hrp.not_ge (hr'.le.trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (h c)) (sub_nonneg.mpr hc.le)))


/-- The spatial regularity needed at the origin of a test path. -/
structure TwiceAtZero (f : ℝ → ℝ) : Prop where
  diff : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ f z
  diff' : DifferentiableAt ℝ (deriv f) 0

/-- The two gradient terms in the displayed evolution of the quotient,
in a principal direction. Here −df/f² is the derivative of the reciprocal. -/
def gradient_terms (h f dh df : ℝ) : ℝ :=
  -2 * dh * (-df / f^2) - 2 * h / f^3 * df * df

theorem gradient_cancellation {h f dh df : ℝ} (hf : 0 < f)
    (hcrit : dh * f - h * df = 0) : gradient_terms h f dh df = 0 := by
  unfold gradient_terms
  field_simp
  linear_combination 2 * df * hcrit

/-- At an extremum of the quotient, the first derivative vanishes.
The gradient terms cancel and the second derivative has the desired sign. -/
theorem quotient_at_extremum {f h : ℝ → ℝ} (hf : TwiceAtZero f) (hh : TwiceAtZero h)
    (hp : ∀ z, 0 < f z) (hs : σ ≠ 0) {b : ℝ}
    (hm : ∀ z, σ * (b - h z / f z) ≤ σ * (b - h 0 / f 0)) :
    σ * (h 0 / f 0 * deriv (deriv f) 0 - deriv (deriv h) 0) ≤ 0 := by
  let g : ℝ → ℝ := fun z => σ * (b - h z / f z)
  let A := fun z => deriv h z * f z - h z * deriv f z
  have he : ∀ᶠ z in 𝓝 (0 : ℝ), HasDerivAt g (σ * -(A z / f z ^ 2)) z := by
    filter_upwards [hf.diff,hh.diff] with z hzf hzh
    exact ((hzh.hasDerivAt.div hzf.hasDerivAt (hp _).ne').const_sub b).const_mul σ
  have hmax : IsLocalMax g 0 := Eventually.of_forall hm
  have hz := hmax.hasDerivAt_eq_zero he.self_of_nhds
  have hcrit : A 0 = 0 :=
    (div_eq_zero_iff.mp (neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs))).resolve_right
      (pow_ne_zero _ (hp 0).ne')
  have hc := gradient_cancellation (hp 0) hcrit
  have df := hf.diff.self_of_nhds.hasDerivAt
  have dh := hh.diff.self_of_nhds.hasDerivAt
  have hA := (hh.diff'.hasDerivAt.mul df).sub (dh.mul hf.diff'.hasDerivAt)
  have he' := ((hA.div (df.pow 2) (pow_ne_zero _ (hp 0).ne')).neg).const_mul σ
  have h2 := second_at_max (f := g) hm (he.mono fun _ e => e.differentiableAt)
    (he'.congr_of_eventuallyEq (he.mono fun _ e => e.deriv))
  have hid : σ * ((h 0 / f 0 * deriv (deriv f) 0 - deriv (deriv h) 0) / f 0 +
      gradient_terms (h 0) (f 0) (deriv h 0) (deriv f 0)) ≤ 0 := by
    convert h2 using 1
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply,gradient_terms]
    field_simp [(hp 0).ne']
    ring
  rw [hc,add_zero,← mul_div_assoc] at hid
  simpa using (div_le_iff₀ (hp 0)).mp hid

variable {X : Type*}

/-- The operator in Lemma 2.1, written in a principal frame. The paths in
the bundle are parallel lifts of the coordinate geodesics. -/
def box (a : Fin n → ℝ) (γ : Fin n → ℝ → X) (f : X → ℝ) : ℝ :=
  ∑ i, a i * deriv (deriv (fun z => f (γ i z))) 0

/-- Directional formulation of the two equations in Lemma 2.1 at an
extremizing unit vector. The speed at a vector is evaluated on the full
curvature tuple at its base point. The coefficient Q is the contraction
of the linearization with the square of the shape operator. The profile
is the signed speed along the line in the direction of the covariant
derivative of the shape operator. -/
structure EvolutionAt (σ : ℝ) (F : (Fin n → ℝ) → ℝ)
    (k : ℝ → X → Fin n → ℝ) (h : ℝ → X → ℝ) (t : ℝ) (x : X) where
  a : Fin n → ℝ
  elliptic : ∀ i, 0 ≤ a i
  γ : Fin n → ℝ → X
  center : ∀ i, γ i 0 = x
  smooth_h : ∀ i, TwiceAtZero (fun z => h t (γ i z))
  smooth_F : ∀ i, TwiceAtZero (fun z => F (k t (γ i z)))
  Q : ℝ
  T : ℝ
  E : ℝ
  B : ℝ
  trace : HasDerivAt (fun z : ℝ => F (k t x + z • (1 : Fin n → ℝ))) T 0
  radial : HasDerivAt (fun z : ℝ => F (k t x + z • k t x)) E 0
  profile : ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  convex : ConvexOn ℝ (Ioo (-radius) radius) profile
  smooth : ∀ z ∈ Ioo (-radius) radius, DifferentiableAt ℝ profile z
  hessian : HasDerivAt (deriv profile) (σ * B) 0
  eq21 : HasDerivAt (fun s => h s x)
    (box a γ (h t) + Q * h t x - (E - F (k t x)) * h t x ^ 2 + B +
      (F (k t x) + E) - T * h t x) t
  eq22 : HasDerivAt (fun s => F (k s x))
    (box a γ (fun y => F (k t y)) + F (k t x) * Q + F (k t x) * T) t

/-- Signed error from the umbilic ratio. -/
def error (σ : ℝ) (F : (Fin n → ℝ) → ℝ)
    (k : ℝ → X → Fin n → ℝ) (h : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  σ * (1 / (n : ℝ) - h t x / F (k t x))

variable {k : ℝ → X → Fin n → ℝ} {h : ℝ → X → ℝ} {t : ℝ} {x : X}

/-- The sign of the diffusion term in the quotient at a spatial maximum
of the signed error. -/
theorem EvolutionAt.diffusion (P : EvolutionAt σ F k h t x) (hs : σ ≠ 0)
    (hp : ∀ y, 0 < F (k t y))
    (hm : ∀ y, error σ F k h t y ≤ error σ F k h t x) :
    σ * (h t x / F (k t x) * box P.a P.γ (fun y => F (k t y)) -
      box P.a P.γ (h t)) ≤ 0 := by
  unfold box
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_nonpos
  intro i _
  have hz : ∀ z, error σ F k h t (P.γ i z) ≤ error σ F k h t (P.γ i 0) := by
    intro z
    rw [P.center]
    exact hm _
  have hw := quotient_at_extremum (P.smooth_F i) (P.smooth_h i)
    (fun z => hp _) hs hz
  rw [P.center] at hw
  convert mul_nonpos_of_nonneg_of_nonpos (P.elliptic i) hw using 1
  ring


variable [NeZero n]

/-- At the extremizing direction, subtract the speed equation (2.2)
from (2.1) after applying the quotient rule. -/
theorem EvolutionAt.reaction (P : EvolutionAt σ F k h t x)
    (H : NormalizedSpeed σ F) (hk : ∀ y i, 0 < k t y i) (hh : 0 ≤ h t x)
    (hm : ∀ y, error σ F k h t y ≤ error σ F k h t x) :
    ∃ d, HasDerivAt (fun z => error σ F k h z x) d t ∧
      d ≤ -(2 * (n : ℝ)) * error σ F k h t x := by
  have hp := fun y => H.positive _ (hk y)
  have he : P.E = F (k t x) := P.radial.unique (H.euler (hk x))
  have hs := H.trace (hk x) P.trace
  have hb := second_variation_nonneg P.radius_pos P.convex P.smooth P.hessian
  have hd := P.diffusion (by rcases H.sign with h|h <;> simp [h]) hp hm
  let C := h t x / F (k t x)
  let L := σ * (C * box P.a P.γ (fun y => F (k t y)) - box P.a P.γ (h t))
  have hc : 0 ≤ C := div_nonneg hh (hp x).le
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let d := L / F (k t x) - σ * P.B / F (k t x) + (σ * P.T - σ * n) * (2 * C) -
    2 * n * error σ F k h t x
  refine ⟨d, ?_, ?_⟩
  · have hq := ((P.eq21.div P.eq22 (hp x).ne').const_sub (1 / (n : ℝ))).const_mul σ
    unfold d L C error
    convert hq using 1
    rw [he]
    field_simp [hn.ne', (hp x).ne']
    ring
  · have h1 : L / F (k t x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd (hp x).le
    have h2 := div_nonneg hb (hp x).le
    have h3 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by positivity : 0 ≤ 2*C)
    dsimp [d]
    linarith

/-- Equation (4.1) and the corresponding comparison for a concave
speed, using a principal direction which minimizes the signed curvature. -/
theorem first_pinching (H : NormalizedSpeed σ F) (hk : ∀ i, 0 < k t x i)
    {i : Fin n} (hi : ∀ j, σ * k t x i ≤ σ * k t x j) :
    σ * (k t x i / F (k t x)) ≤ σ * (k t x i / ∑ j, k t x j) ∧
    σ * (k t x i / ∑ j, k t x j) ≤ σ * (1 / (n : ℝ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsum : 0 < ∑ j, k t x j := Finset.sum_pos (fun j _ => hk j) Finset.univ_nonempty
  have hF := H.positive _ hk
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hF hsum]
    linarith [mul_le_mul_of_nonneg_right (H.mean _ hk) (hk i).le]
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hh
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hsum hn]
    linarith

variable [TopologicalSpace X] [CompactSpace X]

omit [TopologicalSpace X] [CompactSpace X] in
/-- At time s use exactly −cₛ in the convex case and dₛ in the concave
case. The estimates on these quantities are uniform in s. -/
theorem initial_bound (H : NormalizedSpeed σ F)
    (hk : ∀ x i, 0 < k t x i) (hh : ∀ x, 0 ≤ h t x) (hH : ∀ x, h t x ≤ ∑ i, k t x i)
    (hdir : ∀ x i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    {c : ℝ} (hb : σ = -1 → ∀ x, ∑ i, k t x i ≤ c * F (k t x))
    (hmax : ∀ y, error σ F k h t y ≤ error σ F k h t x) :
    0 ≤ error σ F k h t x ∧
      (σ = 1 → error σ F k h t x ≤ 1 / (n : ℝ)) ∧
      (σ = -1 → error σ F k h t x ≤ c - 1 / (n : ℝ)) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => σ * k t x j) Finset.univ_nonempty
  obtain ⟨y,hy,hy'⟩ := hdir x i
  have hp := H.positive _ (hk x)
  refine ⟨le_trans ?_ (hmax y),?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := first_pinching H (hk x) (i := i) (fun j => hi _ (Finset.mem_univ j))
    rw [error,hy,hy',mul_sub]
    exact sub_nonneg.mpr (h₁.trans h₂)
  · intro hσ
    rw [error,hσ,one_mul]
    exact sub_le_self _ (div_nonneg (hh x) hp.le)
  · intro hσ
    have hle := (div_le_iff₀ hp).mpr ((hH x).trans (hb hσ x))
    rw [error,hσ]
    linarith

/-- Maximum principle estimate with the sharp initial error on each
finite slab. Letting s tend to minus infinity gives (4.2). -/
theorem reverse_pinching (H : NormalizedSpeed σ F)
    (hk : ∀ t < 0, ∀ x i, 0 < k t x i) (hh : ∀ t < 0, ∀ x, 0 ≤ h t x)
    (hH : ∀ t < 0, ∀ x, h t x ≤ ∑ i, k t x i)
    (hdir : ∀ t < 0, ∀ x i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : σ = -1 → ∀ t < 0, ∀ x, ∑ i, k t x i ≤ c * F (k t x))
    (hcont : ContinuousOn (fun p : ℝ × X => error σ F k h p.1 p.2) (Iio 0 ×ˢ Set.univ))
    (he : ∀ t < 0, ∀ x, (∀ y, error σ F k h t y ≤ error σ F k h t x) →
      Nonempty (EvolutionAt σ F k h t x))
    (ht : t < 0) (x : X) : error σ F k h t x ≤ 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := 2 * (n : ℝ)
  let M := 1 / (n : ℝ) + c
  have ha : 0 < a := by unfold a; positivity
  have hlim : Tendsto (fun s : ℝ => Real.exp (a*s)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos ha).mpr tendsto_id)
  have he' := (hlim.const_mul (Real.exp (-a*t))).mul_const M
  rw [mul_zero,zero_mul] at he'
  apply ge_of_tendsto he'
  filter_upwards [eventually_le_atBot t] with s hs
  have hs' := hs.trans_lt ht
  have hcs : ContinuousOn (error σ F k h s) Set.univ :=
    hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hs',hz⟩)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩ hcs
  have hmax := fun z => hy (mem_univ z)
  obtain ⟨hpos,hconv,hconc⟩ := initial_bound H (hk s hs') (hh s hs') (hH s hs')
    (hdir s hs') (fun hz => hb hz _ hs') hmax
  have hbound : error σ F k h s y ≤ M := by
    unfold M
    rcases H.sign with hz|hz
    · linarith [hconv hz]
    · linarith [hconc hz,show 0 ≤ 1 / (n : ℝ) by positivity]
  have hsub : Icc s t ×ˢ (Set.univ : Set X) ⊆ Iio 0 ×ˢ Set.univ :=
    fun p hp => ⟨hp.1.2.trans_lt ht,hp.2⟩
  have hslab : error σ F k h t x ≤ Real.exp (-a*(t-s)) * error σ F k h s y := by
    refine positive_maximum_principle hs hpos _ (hcont.mono hsub) hmax ?_ x
    intro r hr z _ hm
    have hr' := hr.2.trans_lt ht
    obtain ⟨P⟩ := he r hr' z hm
    exact P.reaction H (hk _ hr') (hh _ hr' _) hm
  rw [← Real.exp_add,show -a*t + a*s = -a*(t-s) by ring]
  exact hslab.trans (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le)

omit [TopologicalSpace X] [CompactSpace X] in
/-- Equality in the two opposite curvature comparisons forces every
principal curvature to coincide with the umbilic value. -/
theorem equality (H : NormalizedSpeed σ F) (hk : ∀ i, 0 < k t x i)
    (hdir : ∀ i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    (hp : ∀ y, error σ F k h t y ≤ 0) (i : Fin n) :
    k t x i = F (k t x) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hF := H.positive _ hk
  have lower : ∀ j, σ * (F (k t x) / n) ≤ σ * k t x j := by
    intro j
    obtain ⟨y,hy,hy'⟩ := hdir j
    have hh := hp y
    unfold error at hh
    rw [hy,hy',mul_sub] at hh
    have he := mul_le_mul_of_nonneg_right (sub_nonpos.mp hh) hF.le
    rw [mul_assoc, mul_assoc σ _ (F _), div_mul_cancel₀ _ hF.ne'] at he
    convert he using 1
    ring
  have upper : ∑ j, σ * k t x j ≤ ∑ _j : Fin n, σ * (F (k t x) / n) := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (n : ℝ) * (σ * (F (k t x) / n)) = σ * F (k t x) by field_simp]
    exact H.mean _ hk
  have heq : σ * (F (k t x) / n) = σ * k t x i := by
    refine (lower i).eq_or_lt.resolve_right fun hlt => ?_
    exact upper.not_gt (Finset.sum_lt_sum (fun j _ => lower j) ⟨i,Finset.mem_univ _,hlt⟩)
  rcases H.sign with hσ | hσ <;> simpa [hσ] using heq.symm

/-- Theorem 4.1, the pinching argument from the evolution equations in
a principal frame to umbilicity at every time. The index space is the
unit tangent bundle, with `h` the normal curvature in its selected direction. -/
theorem umbilic (H : NormalizedSpeed σ F)
    (hk : ∀ t < 0, ∀ x i, 0 < k t x i) (hh : ∀ t < 0, ∀ x, 0 ≤ h t x)
    (hH : ∀ t < 0, ∀ x, h t x ≤ ∑ i, k t x i)
    (hdir : ∀ t < 0, ∀ x i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : σ = -1 → ∀ t < 0, ∀ x, ∑ i, k t x i ≤ c * F (k t x))
    (hcont : ContinuousOn (fun p : ℝ × X => error σ F k h p.1 p.2) (Iio 0 ×ˢ Set.univ))
    (he : ∀ t < 0, ∀ x, (∀ y, error σ F k h t y ≤ error σ F k h t x) →
      Nonempty (EvolutionAt σ F k h t x))
    (ht : t < 0) (x : X) (i : Fin n) : k t x i = F (k t x) / n :=
  equality H (hk t ht x) (hdir t ht x) (reverse_pinching H hk hh hH hdir hc hb hcont he ht) i

end AncientSphere.Pinching



namespace AncientSphere

open scoped RealInnerProductSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]

/-- A parametrized closed convex hypersurface with inward unit normal.
The final field says that the parametrization covers the entire boundary
of the intersection of its supporting hemispheres. -/
structure ClosedBoundary (P N : Y → E) : Prop where
  normal : Continuous N
  unit : ∀ x, ‖P x‖ = 1
  unit_normal : ∀ x, ‖N x‖ = 1
  orthogonal : ∀ x, ⟪P x,N x⟫ = 0
  covers : ∀ z : E, ‖z‖ = 1 → (∀ x, 0 ≤ ⟪z,N x⟫) → (∃ x, ⟪z,N x⟫ = 0) →
    z ∈ Set.range P

/-- If the sum of the inward normal and a fixed nonnegative multiple of
the position is constant, the entire boundary is the corresponding
geodesic sphere. This includes the case of an equator. -/
theorem ClosedBoundary.spherical_center {P N : Y → E} (h : ClosedBoundary P N)
    {k : ℝ} (hk : 0 ≤ k) {A : E} (hA : ∀ x, N x + k • P x = A) :
    ‖‖A‖⁻¹ • A‖ = 1 ∧ k / ‖A‖ ∈ Ico (0 : ℝ) 1 ∧
      Set.range P = {z : E | ‖z‖ = 1 ∧ ⟪z,‖A‖⁻¹ • A⟫ = k / ‖A‖} := by
  obtain ⟨x₀⟩ := ‹Nonempty Y›
  have ha : ‖A‖^2 = 1 + k^2 := by
    rw [← hA x₀,norm_add_sq_real, norm_smul, h.unit, h.unit_normal, real_inner_smul_right,
      real_inner_comm (P x₀),h.orthogonal,Real.norm_eq_abs,abs_of_nonneg hk]
    ring
  have ha' : k < ‖A‖ := by nlinarith [norm_nonneg A]
  have hp := hk.trans_lt ha'
  have hn : ∀ y, ⟪A,N y⟫ = 1 := by
    intro y
    rw [← hA y,inner_add_left,real_inner_smul_left,h.orthogonal]
    simp [h.unit_normal]
  have hx : ∀ y, ⟪P y,A⟫ = k := by
    intro y
    rw [← hA y,inner_add_right,h.orthogonal,real_inner_smul_right]
    simp [h.unit]
  have hAA : ⟪A,A⟫ = 1 + k^2 := by simpa using ha
  have hnorm : ‖‖A‖⁻¹ • A‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  refine ⟨hnorm,⟨div_nonneg hk hp.le,(div_lt_one hp).mpr ha'⟩,?_⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨h.unit x,?_⟩
    rw [real_inner_smul_right,hx,inv_mul_eq_div]
  rintro ⟨hz,hze⟩
  rw [real_inner_smul_right,inv_mul_eq_div] at hze
  have hzA : ⟪z,A⟫ = k := (div_left_inj₀ hp.ne').mp hze
  have hnonneg (x) : 0 ≤ ⟪z,N x⟫ := by
    have hu := mul_le_of_le_one_right hk
      (show ⟪z,P x⟫ ≤ 1 by simpa [hz,h.unit] using
        (le_abs_self _).trans (abs_real_inner_le_norm z (P x)))
    rw [← hA x,inner_add_right,real_inner_smul_right] at hzA
    linarith
  obtain ⟨x,_,hxmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_const.inner h.normal).continuousOn (f := fun y => ⟪z,N y⟫)
  let r := ⟪z,N x⟫
  have hr : 0 ≤ r := hnonneg x
  have hr0 : r = 0 := by
    by_contra hr'
    let w := z - r • A
    have hw : w ≠ 0 := by
      intro hw0
      have hh := sub_eq_zero.mp hw0
      rw [hh] at hz hzA
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at hz
      rw [real_inner_smul_left,hAA] at hzA
      nlinarith [congrArg (r * ·) ha,congrArg (· * ‖A‖) hz]
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hc : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw'),inv_mul_cancel₀ hw'.ne']
    have hwN (y) : ⟪w,N y⟫ = ⟪z,N y⟫ - r := by
      rw [show w = z - r • A by rfl,inner_sub_left,real_inner_smul_left,hn,mul_one]
    obtain ⟨u,hu⟩ := h.covers _ hc
      (fun y => by
        rw [real_inner_smul_left,hwN]
        exact mul_nonneg (inv_pos.mpr hw').le (sub_nonneg.mpr (hxmin (mem_univ y))))
      ⟨x,by rw [real_inner_smul_left,hwN,show ⟪z,N x⟫ = r by rfl,sub_self,mul_zero]⟩
    have hu' := hx u
    rw [hu,real_inner_smul_left, inv_mul_eq_div,div_eq_iff hw'.ne'] at hu'
    have hwa : ⟪w,A⟫ = k - r * ‖A‖ ^ 2 := by
      rw [show w = z - r • A by rfl,inner_sub_left,hzA,real_inner_smul_left,hAA,ha]
    have hupp : 1 ≤ ‖w‖ + r * ‖A‖ := by
      have hb := norm_add_le w (r • A)
      rw [show w + r • A = z by simp [w],hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at hb
      exact hb
    have hstrict := mul_lt_mul_of_pos_right ha' (mul_pos (hr.lt_of_ne (Ne.symm hr')) hp)
    nlinarith only [hu',hwa,hstrict,mul_le_mul_of_nonneg_left hupp hk]
  exact h.covers z hz hnonneg ⟨x,hr0⟩

theorem ClosedBoundary.spherical {P N : Y → E} (h : ClosedBoundary P N)
    {k : ℝ} (hk : 0 ≤ k) {A : E} (hA : ∀ x, N x + k • P x = A) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c ∈ Ico (0 : ℝ) 1,
      Set.range P = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c} := by
  obtain ⟨he,hc,hset⟩ := h.spherical_center hk hA
  exact ⟨_,he,_,hc,hset⟩

end AncientSphere



namespace AncientSphere.Pinching

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ}

/-- The elementary Codazzi argument for the last implication in Theorem 4.1.
In local coordinates the normal derivative is minus the umbilic curvature
times the derivative of the immersion. Differentiating and commuting the
two derivatives shows that the curvature is locally constant for n ≥ 2. -/
theorem derivative_umbilic_zero (hn : 2 ≤ n)
    {P N : (Fin n → ℝ) → E} {k : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hP : ContDiffAt ℝ 2 P x) (hN : ContDiffAt ℝ 2 N x)
    (hk : DifferentiableAt ℝ k x) (hi : Function.Injective (fderiv ℝ P x))
    (h : ∀ᶠ z in 𝓝 x, fderiv ℝ N z = -k z • fderiv ℝ P z) :
    fderiv ℝ k x = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (hP.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have he : fderiv ℝ N =ᶠ[𝓝 x] (-k) • fderiv ℝ P := h
  have hf := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_smul hk.neg hd,fderiv_neg] at hf
  have hs (v w : Fin n → ℝ) : fderiv ℝ k x v • w = fderiv ℝ k x w • v := by
    have hh := hN.isSymmSndFDerivAt (by simp) v w
    rw [hf] at hh
    change -k x • fderiv ℝ (fderiv ℝ P) x v w +
        (-(fderiv ℝ k x v)) • fderiv ℝ P x w =
        -k x • fderiv ℝ (fderiv ℝ P) x w v +
        (-(fderiv ℝ k x w)) • fderiv ℝ P x v at hh
    rw [hP.isSymmSndFDerivAt (by simp) v w,add_right_inj,neg_smul,neg_smul,neg_inj] at hh
    apply hi
    rw [map_smul,map_smul]
    exact hh
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ k x v = (0 : ℝ)
  by_contra hv
  obtain ⟨i,hi'⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hzero
    have : v = 0 := funext hzero
    simp [this] at hv
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin n) by rw [Fintype.card_fin]; exact hn) i
  have heq := hs v (Pi.single j 1)
  have h₁ := congrFun heq i
  simp [Pi.single_eq_of_ne (Ne.symm hj),hi'] at h₁
  have h₂ := congrFun heq j
  simp [h₁,hv] at h₂


variable {Y : Type*} [TopologicalSpace Y] {P N : Y → E} {κ : Y → Fin n → ℝ}

/-- The differential definition of principal curvatures for an inward
normal, in a local parametrization. The trace is smooth even where
individual ordered eigenvalues need not be differentiable. -/
structure PrincipalCharts (P N : Y → E) (κ : Y → Fin n → ℝ) : Prop where
  chart : ∀ y : Y, ∃ (U : Set (Fin n → ℝ)) (ψ : (Fin n → ℝ) → Y), IsOpen U ∧
    IsPreconnected U ∧ ψ '' U ∈ 𝓝 y ∧
    ∀ x ∈ U, ContDiffAt ℝ 2 (P ∘ ψ) x ∧ ContDiffAt ℝ 2 (N ∘ ψ) x ∧
      DifferentiableAt ℝ (fun z => ∑ i, κ (ψ z) i) x ∧
      Function.Injective (fderiv ℝ (P ∘ ψ) x) ∧
      ∃ B : Module.Basis (Fin n) ℝ (Fin n → ℝ), ∀ i,
        fderiv ℝ (N ∘ ψ) x (B i) = -(κ (ψ x) i) • fderiv ℝ (P ∘ ψ) x (B i)


theorem PrincipalCharts.locally_constant (h : PrincipalCharts P N κ) (hn : 2 ≤ n)
    (k : Y → ℝ) (humb : ∀ y i, κ y i = k y) :
    IsLocallyConstant k ∧ IsLocallyConstant (fun y => N y + k y • P y) := by
  have hc : ∀ y, ∀ᶠ z in 𝓝 y, k z = k y ∧ N z + k z • P z = N y + k y • P y := by
    intro y
    obtain ⟨U,ψ,ho,hconn,hy,hchart⟩ := h.chart y
    let A := P ∘ ψ
    let B := N ∘ ψ
    let f := k ∘ ψ
    have hk (x) (hx : x ∈ U) : DifferentiableAt ℝ f x := by
      have hh := (hchart x hx).2.2.1.const_mul (n : ℝ)⁻¹
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      simpa [f, Function.comp_def,humb,← mul_assoc,hn'.ne'] using hh
    have he (x) (hx : x ∈ U) : fderiv ℝ B x = -f x • fderiv ℝ A x := by
      obtain ⟨b,hb⟩ := (hchart _ hx).2.2.2.2
      have hh : (fderiv ℝ B x).toLinearMap = (-f x • fderiv ℝ A x).toLinearMap := by
        apply b.ext
        intro i
        have hbi := hb i
        rw [humb] at hbi
        exact hbi
      exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hh v
    have hz (x) (hx : x ∈ U) : fderiv ℝ f x = 0 := by
      obtain ⟨hP,hN,_,hi,_⟩ := hchart _ hx
      exact derivative_umbilic_zero hn hP hN (hk _ hx) hi
        (by filter_upwards [ho.mem_nhds hx] with z hz using he z hz)
    have hfc {u v} (hu : u ∈ U) (hv : v ∈ U) := ho.is_const_of_fderiv_eq_zero hconn
      (f := f) (fun x hx => (hk x hx).differentiableWithinAt) (fun x hx => hz x hx) hu hv
    have hd (x) (hx : x ∈ U) : HasFDerivAt (B + f • A) (0 : (Fin n → ℝ) →L[ℝ] E) x := by
      obtain ⟨hP,hN,_⟩ := hchart _ hx
      have da : DifferentiableAt ℝ A x := hP.differentiableAt (by simp)
      have db : DifferentiableAt ℝ B x := hN.differentiableAt (by simp)
      have hh := db.hasFDerivAt.add ((hk _ hx).hasFDerivAt.smul da.hasFDerivAt)
      rw [he _ hx,hz _ hx] at hh
      convert hh using 1
      apply ContinuousLinearMap.ext
      intro v
      change (0 : E) = -f x • fderiv ℝ A x v +
        (f x • fderiv ℝ A x v + (0 : ℝ) • A x)
      rw [zero_smul,add_zero,neg_smul,neg_add_cancel]
    have hgc {u v} (hu : u ∈ U) (hv : v ∈ U) := ho.is_const_of_fderiv_eq_zero hconn
      (f := B + f • A) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).fderiv) hu hv
    obtain ⟨x,hx,rfl⟩ := mem_of_mem_nhds hy
    filter_upwards [hy] with z hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact ⟨hfc hu hx,hgc hu hx⟩
  exact ⟨(IsLocallyConstant.iff_eventually_eq _).mpr (fun y => (hc y).mono fun _ hz => hz.1),
    (IsLocallyConstant.iff_eventually_eq _).mpr (fun y => (hc y).mono fun _ hz => hz.2)⟩



variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [CompactSpace Y] [ConnectedSpace Y] [NeZero n]

open scoped RealInnerProductSpace

/-- Theorem 4.1 in the principal-frame description. The proof uses
(2.1) and (2.2), the two pinching inequalities, and the classification
of closed totally umbilic hypersurfaces. -/
theorem theorem_4_1 (hn : 2 ≤ n) {σ : ℝ} {F : (Fin n → ℝ) → ℝ}
    (H : NormalizedSpeed σ F)
    {k : ℝ → X → Fin n → ℝ} {h : ℝ → X → ℝ}
    (hk : ∀ t < 0, ∀ x i, 0 < k t x i) (hh : ∀ t < 0, ∀ x, 0 ≤ h t x)
    (hH : ∀ t < 0, ∀ x, h t x ≤ ∑ i, k t x i)
    (hdir : ∀ t < 0, ∀ x i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : σ = -1 → ∀ t < 0, ∀ x, ∑ i, k t x i ≤ c * F (k t x))
    (hcont : ContinuousOn (fun p : ℝ × X => error σ F k h p.1 p.2) (Iio 0 ×ˢ Set.univ))
    (he : ∀ t < 0, ∀ x, (∀ y, error σ F k h t y ≤ error σ F k h t x) →
      Nonempty (EvolutionAt σ F k h t x))
    {t : ℝ} (ht : t < 0) (lift : Y → X)
    (hchart : PrincipalCharts P N (k t ∘ lift)) (hclosed : ClosedBoundary P N) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c ∈ Ico (0 : ℝ) 1,
      Set.range P = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c} := by
  let f := fun y => F (k t (lift y)) / n
  have hf : ∀ y i, k t (lift y) i = f y := fun y =>
    umbilic H hk hh hH hdir hc hb hcont he ht (lift y)
  obtain ⟨hl,ha⟩ := hchart.locally_constant hn f hf
  obtain ⟨y⟩ := ‹ConnectedSpace Y›.toNonempty
  have hp : 0 ≤ f y := (hf y 0) ▸ (hk t ht (lift y) 0).le
  refine hclosed.spherical hp (A := N y + f y • P y) ?_
  intro z
  have hh' := ha.apply_eq_of_preconnectedSpace z y
  rw [hl.apply_eq_of_preconnectedSpace z y] at hh'
  exact hh'

end AncientSphere.Pinching

