module

public import AncientSphere.Evolution

/-!
# Strict convexity of non-equatorial ancient solutions

The strong maximum principle in Remark 4.3 is proved by transporting
a positive bump in a local chart. Only the linearized scalar operator
is used in that argument.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Strict

open Pinching Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {u : ℝ → E → ℝ} {x y : E} {s t : ℝ}

/-- The scalar equation (2.2) on a bounded coordinate ball. The vectors
vᵢ are principal directions in these coordinates. The vector b is the
first-order term of the covariant Hessian. -/
structure ScalarJet (n : ℕ) (u : ℝ → E → ℝ) (t : ℝ) (x : E) (l L C : ℝ) where
  a : Fin n → ℝ
  v : Fin n → E
  b : E
  c : ℝ
  weight : ∀ i, 0 ≤ a i
  elliptic : ∀ z : E, l * ‖z‖^2 ≤ ∑ i, a i * ⟪z,v i⟫^2
  trace : ∑ i, a i * ‖v i‖^2 ≤ L
  drift : ‖b‖ ≤ L
  reaction : c ∈ Icc 0 C
  smooth : Smooth (u t) x
  eq22 : HasDerivAt (fun r => u r x)
    ((∑ i, a i * D2 (v i) (u t) x) + D b (u t) x + c * u t x) t

/-- An elementary local second derivative test. -/
private theorem local_second {f : ℝ → ℝ} (hm : IsLocalMax f 0)
    (hd : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ f z)
    (hd' : DifferentiableAt ℝ (deriv f) 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hpos
  have hp : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < deriv f z ∧ DifferentiableAt ℝ f z ∧ f z ≤ f 0 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hd'.hasDerivAt).2.eventually
      (lt_mem_nhds hpos),self_mem_nhdsWithin,hd.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝 (0:ℝ), f z ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds]
      with z hz hz' hdif hz0
    rw [slope_def_field, hm.deriv_eq_zero, sub_zero, sub_zero] at hz
    exact ⟨by simpa using (lt_div_iff₀ (show 0 < z from hz')).mp hz,hdif,hz0⟩
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hf : DifferentiableOn ℝ f (Icc 0 c) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hz'
    · exact hd.self_of_nhds.differentiableWithinAt
    · exact (hb' ⟨hz',hz.2.trans_lt hc'⟩).2.1.differentiableWithinAt
  obtain ⟨r,hr,hr'⟩ := exists_deriv_eq_slope f hc hf.continuousOn (hf.mono Ioo_subset_Icc_self)
  have hrp := (hb' (show r ∈ Ioo 0 b from ⟨hr.1,hr.2.trans hc'⟩)).1
  exact hrp.not_ge (hr'.le.trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hb' ⟨hc,hc'⟩).2.2) (sub_nonneg.mpr hc.le)))

theorem maximal_jet {f g : E → ℝ} (hf : Smooth f x) (hg : Smooth g x)
    (hm : IsLocalMax (f - g) x) (v : E) :
    D v f x = D v g x ∧ D2 v f x ≤ D2 v g x := by
  have ht : Tendsto (fun z : ℝ => x + z • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun z : ℝ => x + z • v) by fun_prop).tendsto 0
  let F := fun z : ℝ => f (x + z • v)
  let G := fun z : ℝ => g (x + z • v)
  have h : IsLocalMax (F-G) 0 := by
    filter_upwards [ht.eventually hm] with z hz
    simpa [F,G] using hz
  obtain ⟨df,hdf⟩ := line_second v hf (r := F) EventuallyEq.rfl
  obtain ⟨dg,hdg⟩ := line_second v hg (r := G) EventuallyEq.rfl
  have he : deriv (F-G) =ᶠ[𝓝 0] deriv F - deriv G := by
    filter_upwards [df.diff,dg.diff] with z hf' hg'
    exact deriv_sub hf' hg'
  have dd := (df.diff'.sub dg.diff').congr_of_eventuallyEq he
  have h2 := local_second h (by
    filter_upwards [df.diff,dg.diff] with z hf' hg'
    exact hf'.sub hg') dd
  rw [he.deriv_eq,deriv_sub df.diff' dg.diff',hdf,hdg] at h2
  have hF : HasDerivAt F (D v f x) 0 := by simpa [F] using line_derivative (r := 0) v hf.diff
  have hG : HasDerivAt G (D v g x) 0 := by simpa [G] using line_derivative (r := 0) v hg.diff
  exact ⟨sub_eq_zero.mp (h.hasDerivAt_eq_zero (hF.sub hG)),sub_nonpos.mp h2⟩


def q (r : ℝ) (y x : E) := r^2 - ⟪x-y,x-y⟫
def bump (A r : ℝ) (y x : E) := A * q r y x ^ 2

theorem q_eq (r : ℝ) (y x : E) : q r y x = r^2 - ‖x-y‖^2 := by simp [q]

theorem smooth_bump (A r : ℝ) (y x : E) : Smooth (bump A r y) x := by
  apply Eventually.of_forall
  intro z
  have hh : ContDiffAt ℝ ∞ (fun w : E => w-y) z := by fun_prop
  exact contDiffAt_const.mul ((contDiffAt_const.sub (hh.inner ℝ hh)).pow 2)

theorem derivatives (A r : ℝ) (y x v : E) :
    D v (bump A r y) x = -4 * A * q r y x * ⟪x-y,v⟫ ∧
    D2 v (bump A r y) x = A * (8 * ⟪x-y,v⟫ ^ 2 - 4 * q r y x * ‖v‖ ^ 2) := by
  let R := fun z : ℝ => x + z • v - y
  let Q := fun z : ℝ => q r y (x + z • v)
  let B := fun z : ℝ => bump A r y (x + z • v)
  have hr (z : ℝ) : HasDerivAt R v z := by
    simpa [R] using (((hasDerivAt_id' z).smul_const v).const_add x).sub_const y
  have hq (z : ℝ) : HasDerivAt Q (-(2 * ⟪R z,v⟫)) z := by
    have hh := ((hr z).inner ℝ (hr z)).const_sub (r^2)
    rw [real_inner_comm (R z) v,← two_mul] at hh
    exact hh
  have hb (z : ℝ) : HasDerivAt B (-4*A*Q z*⟪R z,v⟫) z := by
    convert ((hq z).pow 2).const_mul A using 1
    · rfl
    norm_num
    ring
  have hd : deriv B = fun z => -4*A*Q z*⟪R z,v⟫ := funext fun z => (hb z).deriv
  have hr0 : R 0 = x-y := by simp [R]
  have hq0 : Q 0 = q r y x := by simp [Q]
  constructor
  · have hh := line_derivative (r := 0) v (smooth_bump A r y x).diff
    simp only [sub_zero] at hh
    rw [hh.unique (hb 0),hr0,hq0]
  · have he := (line_second v (smooth_bump A r y x) (r := B) EventuallyEq.rfl).2
    have hh := ((hq 0).const_mul (-4*A)).mul ((hr 0).inner ℝ (hasDerivAt_const _ v))
    rw [← he,hd]
    refine hh.deriv.trans ?_
    rw [hr0,hq0,inner_zero_right,real_inner_self_eq_norm_sq]
    ring

theorem bump_time {A K r : ℝ} {a : ℝ → ℝ} {y : ℝ → E} {v : E}
    (ha : HasDerivAt a (-K * A) t) (ha' : a t = A) (hy : HasDerivAt y v t) :
    HasDerivAt (fun z => bump (a z) r (y z) x)
      (A * (-K * q r (y t) x ^ 2 + 4 * q r (y t) x * ⟪x-y t,v⟫)) t := by
  have hh := hy.const_sub x
  have hq : HasDerivAt (fun z => q r (y z) x) (2 * ⟪x-y t,v⟫) t := by
    have h := (hh.inner ℝ hh).const_sub (r^2)
    rw [inner_neg_right,inner_neg_left,real_inner_comm (x-y t) v] at h
    convert h using 1
    · rfl
    ring
  convert ha.mul (hq.pow 2) using 1
  · rfl
  rw [ha']
  norm_num
  ring


variable {l L C : ℝ}

/-- The exponential rate is chosen by completing a square. -/
def rate (l L r d : ℝ) :=
  (4 * (r*d + L + r*L) + 8*l)^2 / (8*l*r^2)

private theorem rate_bound {r d : ℝ} (hl : 0 < l) (hr : 0 < r) (z : ℝ) :
    (4 * (r*d + L + r*L) + 8*l) * z ≤ rate l L r d * z^2 + 8*l*r^2 := by
  let R := 8*l*r^2
  let M := 4 * (r*d + L + r*L) + 8*l
  have hp : 0 < R := by unfold R; positivity
  change M*z ≤ M^2 / R * z^2 + R
  field_simp
  nlinarith only [sq_nonneg (M*z-R),sq_nonneg (M*z),sq_nonneg R]

/-- At a positive interior maximum of the moving bump minus the speed,
the time derivative of their difference is nonpositive. -/
theorem ScalarJet.comparison (H : ScalarJet n u t x l L C)
    (hl : 0 < l) (hu : 0 ≤ u t x)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r) (v : E) (hd : ‖x-y‖ ≤ r)
    (hm : IsLocalMax (bump A r y - u t) x) :
    A * (-rate l L r ‖v‖ * q r y x ^ 2 + 4 * q r y x * ⟪x-y,v⟫) ≤
      (∑ i, H.a i * D2 (H.v i) (u t) x) + D H.b (u t) x + H.c * u t x := by
  have hq : 0 ≤ q r y x := by rw [q_eq]; exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  have he (z) := maximal_jet (smooth_bump A r y x) H.smooth hm z
  have hdiff : A * (8*l*‖x-y‖^2 - 4*q r y x*L) ≤
      ∑ i, H.a i * D2 (H.v i) (u t) x := by
    calc
      _ ≤ A * (8*(∑ i, H.a i * ⟪x-y,H.v i⟫^2) - 4*q r y x*(∑ i, H.a i * ‖H.v i‖^2)) := by
        apply mul_le_mul_of_nonneg_left _ hA.le
        linarith only [H.elliptic (x-y),mul_le_mul_of_nonneg_left H.trace hq]
      _ = ∑ i, H.a i * D2 (H.v i) (bump A r y) x := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [(derivatives _ _ _ _ _).2]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (he (H.v i)).2 (H.weight i)
  have hvel : ⟪x-y,v⟫ ≤ r * ‖v‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
  have hb : ⟪x-y,H.b⟫ ≤ r * L :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hd H.drift (norm_nonneg _) hr.le))
  have hr' := rate_bound (L := L) (d := ‖v‖) hl hr (q r y x)
  have hq' := q_eq r y x
  have haux : -rate l L r ‖v‖ * q r y x ^ 2 + 4 * q r y x * ⟪x-y,v⟫ ≤
      8*l*‖x-y‖^2 - 4*q r y x*L - 4*q r y x*⟪x-y,H.b⟫ := by
    linarith only [hr', mul_le_mul_of_nonneg_left hvel hq,
      mul_le_mul_of_nonneg_left hb hq,congrArg (l * ·) hq']
  rw [← (he H.b).1,(derivatives _ _ _ _ _).1]
  linarith only [mul_le_mul_of_nonneg_left haux hA.le,hdiff,mul_nonneg H.reaction.1 hu]


variable [FiniteDimensional ℝ E]

/-- Comparison with a ball transported inside the coordinate patch. -/
theorem move_ball (hst : s < t) (hl : 0 < l)
    (hc : ContinuousOn (fun p : ℝ × E => u p.1 p.2)
      (Icc s t ×ˢ Metric.closedBall 0 1))
    (hu : ∀ τ ∈ Icc s t, ∀ z ∈ Metric.closedBall (0 : E) 1, 0 ≤ u τ z)
    (hj : ∀ τ ∈ Icc s t, ∀ z ∈ Metric.closedBall (0 : E) 1, Nonempty (ScalarJet n u τ z l L C))
    {m : ℝ → E} {v : E} (hm : ∀ τ, HasDerivAt m v τ)
    (hpath : ∀ τ ∈ Icc s t, ‖m τ‖ ≤ 1/2)
    {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (hA : 0 < A)
    (hi : ∀ z : E, ‖z-m s‖ ≤ r → A*r^4 ≤ u s z) :
    0 < u t (m t) := by
  let K := rate l L r ‖v‖
  let a := fun τ => A * Real.exp (-K * (τ-s))
  let D := {p : ℝ × E | p.1 ∈ Icc s t ∧ ‖p.2 - m p.1‖ ≤ r}
  let U := fun τ z => bump (a τ) r (m τ) z - u τ z
  have cm : Continuous m := continuous_iff_continuousAt.mpr fun τ => (hm τ).continuousAt
  have hsub : D ⊆ Icc s t ×ˢ Metric.closedBall (0 : E) 1 := by
    rintro ⟨τ,z⟩ ⟨hτ,hz⟩
    refine ⟨hτ,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖z-m τ‖ ≤ r at hz
    exact (norm_le_norm_sub_add z (m τ)).trans (by linarith [hpath τ hτ])
  have hd : IsCompact D := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset ?_ hsub
    exact (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_snd.sub (cm.comp continuous_fst)).norm continuous_const)
  have hc' : ContinuousOn (fun p : ℝ × E => U p.1 p.2) D := by
    have hB : Continuous (fun p : ℝ × E => bump (a p.1) r (m p.1) p.2) := by
      simp only [bump,q_eq,a]
      fun_prop
    exact hB.continuousOn.sub (hc.mono hsub)
  have ha (τ) : 0 < a τ := mul_pos hA (Real.exp_pos _)
  have hmt : (t,m t) ∈ D := ⟨⟨hst.le,le_rfl⟩,by simpa using hr.le⟩
  suffices hh : U t (m t) ≤ Real.exp (-(0:ℝ)*(t-s)) * 0 by
    rw [mul_zero] at hh
    have hs : 0 < bump (a t) r (m t) (m t) := by
      simp only [bump,q_eq,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,sub_zero]
      exact mul_pos (ha _) (by positivity)
    exact hs.trans_le (sub_nonpos.mp hh)
  refine positive_maximum_principle_on hd (fun p hp => hp.1) le_rfl U hc' ?_ ?_ _ hmt
  · intro z hz
    have hh : ‖z-m s‖ ≤ r := hz.2
    have hq : q r (m s) z ∈ Icc 0 (r^2) := by
      rw [q_eq]
      exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hh 2),
        sub_le_self _ (sq_nonneg _)⟩
    apply sub_nonpos.mpr
    apply le_trans _ (hi _ hh)
    rw [bump,show a s = A by simp [a],show 4 = 2*2 by norm_num,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1 hq.2 2) hA.le
  intro τ hτ z hz hpos hmax
  have hz' := hsub hz
  have hn := hu _ hz'.1 _ hz'.2
  have hlt : ‖z-m τ‖ < r := by
    refine (show ‖z-m τ‖ ≤ r from hz.2).lt_of_ne fun heq => ?_
    have hB : bump (a τ) r (m τ) z = 0 := by simp [bump,q_eq,heq]
    exact (sub_pos.mp hpos).not_ge (hB.le.trans hn)
  have hτ' : τ ∈ Icc s t := hz'.1
  constructor
  · have hh : ∀ᶠ ρ in 𝓝 τ, ‖z - m ρ‖ < r :=
      (continuous_const.sub cm).norm.continuousAt.eventually (gt_mem_nhds hlt)
    obtain ⟨q,hq,hq'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
      (show {ρ | ‖z-m ρ‖ < r} ∈ 𝓝[<] τ from hh.filter_mono nhdsWithin_le_nhds)
    refine ⟨max q s,max_lt hq hτ.1,?_⟩
    intro ρ hρ
    refine ⟨⟨(le_max_right _ _).trans hρ.1,hρ.2.trans hτ.2⟩,?_⟩
    rcases hρ.2.eq_or_lt with rfl|hlt'
    · exact hlt.le
    · exact le_of_lt (hq' ⟨(le_max_left _ _).trans hρ.1,hlt'⟩)
  · obtain ⟨H⟩ := hj _ hz'.1 _ hz'.2
    have hm' : IsLocalMax (bump (a τ) r (m τ) - u τ) z := by
      filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds hlt)] with z' hz''
      exact hmax z' ⟨hτ',le_of_lt hz''⟩
    have hdA : HasDerivAt a (-K * a τ) τ := by
      convert ((((hasDerivAt_id' τ).sub_const s).const_mul (-K)).exp.const_mul A) using 1
      unfold a
      ring
    have hb := bump_time (x := z) (r := r) hdA rfl (hm τ)
    refine ⟨_,hb.sub H.eq22,?_⟩
    rw [neg_zero,zero_mul]
    exact sub_nonpos.mpr (H.comparison hl hn (ha τ) hr v hlt.le hm')


/-- Positivity at one point propagates to the centre of its chart in any
positive amount of time. -/
theorem propagate (hst : s < t) (hl : 0 < l)
    (hc : ContinuousOn (fun p : ℝ × E => u p.1 p.2)
      (Icc s t ×ˢ Metric.closedBall 0 1))
    (hu : ∀ τ ∈ Icc s t, ∀ z ∈ Metric.closedBall (0 : E) 1, 0 ≤ u τ z)
    (hj : ∀ τ ∈ Icc s t, ∀ z ∈ Metric.closedBall (0 : E) 1, Nonempty (ScalarJet n u τ z l L C))
    (hx : x ∈ Metric.ball (0:E) (1/2)) (h : 0 < u s x) : 0 < u t 0 := by
  let m := fun τ : ℝ => ((t-τ)/(t-s)) • x
  have hp := sub_pos.mpr hst
  have ms : m s = x := by simp [m,hp.ne']
  have mt : m t = 0 := by simp [m]
  have hm (τ) : HasDerivAt m ((-1/(t-s)) • x) τ :=
    (((hasDerivAt_id' τ).const_sub t).div_const (t-s)).smul_const x
  have hpath (τ : ℝ) (hτ : τ ∈ Icc s t) : ‖m τ‖ ≤ 1/2 := by
    have hr := div_nonneg (sub_nonneg.mpr hτ.2) hp.le
    have h1 := (div_le_one hp).mpr (sub_le_sub_left hτ.1 t)
    rw [show m τ = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      (by simpa using (Metric.mem_ball.mp hx).le)
  have hc' : ContinuousOn (u s) (Metric.closedBall 0 1) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hz => ⟨⟨le_rfl,hst.le⟩,hz⟩
  have hcx := hc'.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hx))
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp
    (show {z | u s x / 2 < u s z} ∈ 𝓝 x from hcx.eventually (lt_mem_nhds (half_lt_self h)))
  let r := min (R/2) (1/2)
  have hr : 0 < r := by unfold r; positivity
  rw [← mt]
  refine move_ball hst hl hc hu hj hm hpath hr (min_le_right _ _)
    (div_pos (half_pos h) (pow_pos hr 4)) ?_
  intro z hz
  rw [div_mul_cancel₀ _ (pow_pos hr 4).ne']
  rw [ms,← dist_eq_norm] at hz
  exact le_of_lt (hR' (Metric.mem_ball.mpr (hz.trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hR)))))

variable {Y : Type*} [TopologicalSpace Y] {w : ℝ → Y → ℝ} {p : Y}

/-- Local charts for the linear equation on a compact hypersurface.
Bounds on the ellipticity, trace, drift and reaction are only required on
compact time intervals. -/
structure ScalarEquation (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ℝ → Y → ℝ) where
  φ : Y → E → Y
  center : ∀ y, φ y 0 = y
  covers : ∀ y, φ y '' Metric.ball 0 (1/2) ∈ 𝓝 y
  charts : ∀ y, ContinuousOn (φ y) (Metric.closedBall 0 1)
  nonneg : ∀ t < 0, ∀ y, 0 ≤ w t y
  continuous : ContinuousOn (fun p : ℝ × Y => w p.1 p.2) (Iio 0 ×ˢ univ)
  bounds : ∀ s t : ℝ, s < t → t < 0 → ∃ C : ℝ, ∀ y, ∃ l L : ℝ, 0 < l ∧
    ∀ τ ∈ Icc s t, ∀ z ∈ Metric.closedBall 0 1,
      Nonempty (ScalarJet n (fun r z => w r (φ y z)) τ z l L C)

namespace ScalarEquation

variable (H : ScalarEquation n E w)
include H

theorem vanishes_before (hst : s < t) (ht : t < 0) (hp : w t p = 0)
    {y : Y} (hy : y ∈ H.φ p '' Metric.ball 0 (1/2)) : w s y = 0 := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨C,hC⟩ := H.bounds s t hst ht
  obtain ⟨l,L,hl,hj⟩ := hC p
  let U := fun τ z => w τ (H.φ p z)
  have hc : ContinuousOn (fun q : ℝ × E => U q.1 q.2)
      (Icc s t ×ˢ Metric.closedBall 0 1) :=
    H.continuous.comp (continuous_fst.continuousOn.prodMk
      ((H.charts p).comp continuous_snd.continuousOn (show MapsTo Prod.snd
        (Icc s t ×ˢ Metric.closedBall (0:E) 1) (Metric.closedBall 0 1) from fun _ hz => hz.2))) fun _ hz =>
        ⟨hz.1.2.trans_lt ht,mem_univ _⟩
  refine le_antisymm (le_of_not_gt fun h => ?_) (H.nonneg _ (hst.trans ht) _)
  have h0 := propagate hst hl hc (fun τ hτ z _ => H.nonneg _ (hτ.2.trans_lt ht) _) hj hx h
  simp [U,H.center,hp] at h0

theorem vanishes_everywhere [PreconnectedSpace Y] (ht : t < 0) (hp : w t p = 0) :
    ∀ s < t, ∀ y, w s y = 0 := by
  let Z := {y | ∀ q < t, w q y = 0}
  have hp' : p ∈ Z := fun _ hq => H.vanishes_before hq ht hp (mem_of_mem_nhds (H.covers _))
  have ho : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    refine mem_of_superset (H.covers y) ?_
    intro z hz q hq
    obtain ⟨r,hqr,hr⟩ := exists_between hq
    exact H.vanishes_before hqr (hr.trans ht) (hy r hr) hz
  have hc : IsClosed Z := by
    have he : Z = ⋂ q, ⋂ _ : q < t, {y | w q y = 0} := by ext; simp [Z]
    rw [he]
    refine isClosed_iInter fun q => isClosed_iInter fun hq => ?_
    have hw : Continuous (w q) :=
      H.continuous.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
        ⟨hq.trans ht,mem_univ _⟩
    exact isClosed_eq hw continuous_const
  have hz : Z = univ := (show IsClopen Z from ⟨hc,ho⟩).eq_univ ⟨p,hp'⟩
  intro s hs y
  exact (show y ∈ Z by rw [hz]; exact mem_univ _) _ hs


omit [FiniteDimensional ℝ E] in
/-- Uniqueness for the zero initial value, via the weak maximum principle. -/
theorem vanishes_after [CompactSpace Y] (hst : s < t) (ht : t < 0)
    (hs : ∀ y, w s y = 0) : ∀ y, w t y = 0 := by
  obtain ⟨C,hC⟩ := H.bounds s t hst ht
  intro y
  have hc : ContinuousOn (fun p : ℝ × Y => w p.1 p.2) (Icc s t ×ˢ univ) :=
    H.continuous.mono fun _ hz => ⟨hz.1.2.trans_lt ht,hz.2⟩
  suffices hh : w t y ≤ Real.exp (-(-C) * (t-s)) * 0 by
    rw [mul_zero] at hh
    exact le_antisymm hh (H.nonneg _ ht _)
  refine positive_maximum_principle hst.le le_rfl w hc (fun z => (hs z).le) ?_ y
  intro τ hτ z hp hm
  obtain ⟨l,L,_,hj⟩ := hC z
  obtain ⟨J⟩ := hj _ ⟨hτ.1.le,hτ.2⟩ 0 (Metric.mem_closedBall_self (by norm_num))
  let U := fun r x => w r (H.φ z x)
  have he : IsLocalMax (U τ - fun _ => 0) 0 :=
    Eventually.of_forall fun x => by simpa [U,H.center] using hm (H.φ z x)
  have h0 : Smooth (fun _ : E => (0:ℝ)) 0 := Eventually.of_forall fun _ => contDiffAt_const
  have htest (v) := maximal_jet J.smooth h0 he v
  have hd : D J.b (U τ) 0 = 0 := by rw [(htest J.b).1]; simp [D]
  have h2 : (∑ i, J.a i * D2 (J.v i) (U τ) 0) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (J.weight _) ((htest _).2.trans_eq (d2_const _ _ _))
  have hj' : HasDerivAt (fun r => w r z)
      ((∑ i, J.a i * D2 (J.v i) (U τ) 0) + D J.b (U τ) 0 + J.c * w τ z) τ := by
    simpa only [H.center,U] using J.eq22
  refine ⟨_,hj',?_⟩
  rw [neg_neg,hd,add_zero]
  exact (add_le_of_nonpos_left h2).trans (mul_le_mul_of_nonneg_right J.reaction.2 hp.le)

/-- Strong maximum principle for nonnegative solutions on a connected
compact hypersurface. -/
theorem positive [CompactSpace Y] [PreconnectedSpace Y]
    (hw : ∃ q < 0, ∃ z, 0 < w q z) (ht : t < 0) (y : Y) : 0 < w t y := by
  refine (H.nonneg _ ht _).lt_of_ne fun hy => ?_
  obtain ⟨q,hq,z,hz⟩ := hw
  obtain ⟨s,hs⟩ := exists_lt (min q t)
  obtain ⟨hsq,hst⟩ := lt_min_iff.mp hs
  have he := H.vanishes_everywhere ht hy.symm _ hst
  exact hz.ne' (H.vanishes_after hsq hq he z)

end ScalarEquation


section boundary

variable {F : (Fin n → ℝ) → ℝ} {k : Fin n → ℝ}
    (H : NormalizedSpeed 1 F) (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k)
    (hk : ∀ i, 0 ≤ k i)

private theorem add_pos_id (hk : ∀ i, 0 ≤ k i) {z : ℝ} (hz : 0 < z) :
    ∀ i, 0 < (k + z • (1 : Fin n → ℝ)) i := by
  intro i
  simpa using add_pos_of_nonneg_of_pos (hk i) hz

private theorem to_boundary (k : Fin n → ℝ) :
    Tendsto (fun z : ℝ => k + z • (1 : Fin n → ℝ)) (𝓝[>] 0) (𝓝 k) := by
  have h : Continuous (fun z : ℝ => k + z • (1 : Fin n → ℝ)) := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

include H hc hk

/-- Continuity extends the first comparison in (4.1) to the closed cone. -/
theorem mean [NeZero n] : ∑ i, k i ≤ F k := by
  apply le_of_tendsto_of_tendsto (tendsto_finsetSum _ (fun i _ =>
    (tendsto_pi_nhds.mp (to_boundary k)) i)) ((hc k hk).tendsto.comp (to_boundary k))
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa only [one_mul,Function.comp_apply] using H.mean _ (add_pos_id hk (show 0 < z from hz))

theorem radial : HasDerivAt (fun z : ℝ => F (k + z • k)) (F k) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const (F k)
  rw [one_mul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with z hz
  have h1 : 0 < 1+z := by linarith
  change F (k + z • k) = (1 + z) * F k
  rw [show k + z • k = (1 + z) • k by rw [add_smul, one_smul]]
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hc ((1+z) • k) (fun i => mul_nonneg h1.le (hk i))).tendsto.comp ((to_boundary k).const_smul (1+z)))
    (((hc k hk).tendsto.comp (to_boundary k)).const_mul (1+z))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact H.homogeneous _ (add_pos_id hk (show 0 < r from hr)) _ h1

theorem trace_bound {T : ℝ}
    (hd : HasDerivAt (fun z : ℝ => F (k + z • (1 : Fin n → ℝ))) T 0) :
    T ≤ n := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z at hz
  let l := z • (1 : Fin n → ℝ)
  have hl : ∀ i, 0 < l i := by simpa [l] using fun _ : Fin n => hz
  have h : F (k+l) ≤ F k + F l := by
    refine le_of_tendsto_of_tendsto
      ((hc (k+l) (fun i => add_nonneg (hk i) (hl i).le)).tendsto.comp
        ((to_boundary k).add_const l))
      (((hc k hk).tendsto.comp (to_boundary k)).add_const (F l)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [one_mul,Function.comp_apply] using H.add (add_pos_id hk (show 0 < r from hr)) hl
  have h' : F l = z*n := (H.homogeneous 1 (fun _ => one_pos) _ hz).trans (by rw [H.one])
  simp only [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ hz]
  change F (k+l) - F k ≤ _
  linarith

end boundary


section minimum

variable {F : (Fin n → ℝ) → ℝ} {k : Fin n → ℝ}
    {X : Type*} {x : X} {r : ℝ → X → ℝ} {κ : ℝ → X → Fin n → ℝ}
    (H : NormalizedSpeed 1 F) (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k)
    [NeZero n]

include H hc

/-- The lower bound for the ambient curvature term in Remark 4.3. -/
theorem reaction (hk : ∀ i, 0 ≤ k i) {m T R : ℝ} (hm : 0 ≤ m) (hm' : ∀ i, m ≤ k i)
    (ht : HasDerivAt (fun z : ℝ => F (k + z • (1 : Fin n → ℝ))) T 0)
    (hr : HasDerivAt (fun z : ℝ => F (k + z • k)) R 0)
    (hf : 0 < F k) : 0 < F k + R - T * m := by
  have hd : n*m ≤ ∑ i, k i := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm' i))
  calc
    0 < F k := hf
    _ ≤ F k + (∑ i, k i) - n*m := by linarith
    _ ≤ F k + F k - n*m := by linarith [mean H hc hk]
    _ ≤ F k + R - T*m := by
      rw [hr.unique (radial H hc hk)]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (trace_bound H hc hk ht) hm) _

/-- If the minimum curvature vanished, the reaction term in (2.1)
would force its time derivative to be strictly positive. -/
theorem at_zero (ht : t < 0) (hk : ∀ i, 0 ≤ κ t x i)
    (hr : ∀ τ < 0, ∀ z, 0 ≤ r τ z)
    (hf : 0 < F (κ t x)) (h0 : r t x = 0)
    (P : EvolutionAt 1 F κ r t x) : False := by
  have hr' : IsLocalMin (fun τ => r τ x) t := by
    filter_upwards [gt_mem_nhds ht] with τ hτ
    exact h0.le.trans (hr _ hτ _)
  have he := hr'.hasDerivAt_eq_zero P.eq21
  have hd : 0 ≤ box P.a P.γ (r t) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (P.elliptic i)
    let g := fun z => r t (P.γ i z)
    have h : ∀ z, -g z ≤ -g 0 := by
      intro z
      simp only [g,P.center,h0,neg_le_neg_iff]
      exact hr _ ht _
    have hs := P.smooth_h i
    have hh : HasDerivAt (deriv (-g)) (-deriv (deriv g) 0) 0 := by
      refine hs.diff'.hasDerivAt.neg.congr_of_eventuallyEq ?_
      filter_upwards [hs.diff] with z hz
      exact hz.hasDerivAt.neg.deriv
    exact neg_nonpos.mp (second_at_max h (hs.diff.mono fun _ hz => hz.neg) hh)
  have hB := second_variation_nonneg P.radius_pos P.convex P.smooth P.hessian
  have hR := reaction H hc hk (m := 0) le_rfl hk P.trace P.radial hf
  rw [h0] at he
  linarith

end minimum


section geometry

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {F : (Fin n → ℝ) → ℝ} {k : ℝ → E → Fin n → ℝ}

/-- The smooth principal normal coordinates used for Lemma 2.1, with their
change of spatial variables β to a fixed material chart. At the centre
the linearization weights are the positive derivatives of the speed. -/
structure CoordinateFrame (V B : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (F : (Fin n → ℝ) → ℝ) (k : ℝ → E → Fin n → ℝ) (t : ℝ) (x : E) where
  X : V → B
  N : V → B
  p : V
  T : V
  v : Fin n → V
  f : V → ℝ
  h : Fin n → V → ℝ
  a : Fin n → ℝ
  S : Forms n → ℝ
  frame : Frame X N p T v f (k t x) h
  speed : Spectral X N p v f (k t x) a S
  diagonal : ∀ u, ∀ᶠ z : ℝ in 𝓝 0,
    F (k t x + z • u) = S (forms X N v p + z • diagForm u)
  increasing : ∀ i, 0 < a i
  β : V → E
  center : β p = x
  regular : Smooth β p
  span : ∀ d : E, d ≠ 0 → ∃ i, ⟪d,D (v i) β p⟫ ≠ 0
  smooth : Smooth (F ∘ k t) x
  timeF : (fun s => F (k s x)) =ᶠ[𝓝 t] fun s => f (p + (s-t) • T)
  spaceF : ∀ i, ∀ᶠ r : ℝ in 𝓝 0, f (p + r • v i) = F (k t (β (p + r • v i)))

namespace CoordinateFrame

variable (P : CoordinateFrame V B F k t x)

def direction (i : Fin n) : E := D (P.v i) P.β P.p
def symbol (d : E) := ∑ i, P.a i * ⟪d,P.direction i⟫^2
def trace := ∑ i, P.a i * ‖P.direction i‖^2
def drift := ∑ i, P.a i • D2 (P.v i) P.β P.p
def reaction := (∑ i, P.a i * k t x i ^ 2) + ∑ i, P.a i

omit [FiniteDimensional ℝ E] in
theorem symbol_pos {d : E} (hd : ‖d‖ = 1) : 0 < P.symbol d := by
  obtain ⟨i,hi⟩ := P.span d (norm_ne_zero_iff.mp (hd.symm ▸ one_ne_zero))
  exact Finset.sum_pos' (fun j _ => mul_nonneg (P.increasing j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (P.increasing _) (sq_pos_of_ne_zero hi)⟩

omit [FiniteDimensional ℝ E] in
theorem elliptic (hl : ∀ d, ‖d‖ = 1 → l ≤ P.symbol d) (d : E) : l * ‖d‖^2 ≤ P.symbol d := by
  by_cases hd : d = 0
  · simp [hd,symbol]
  have h := norm_pos_iff.mpr hd
  have he : P.symbol (‖d‖⁻¹ • d) * ‖d‖^2 = P.symbol d := by
    unfold symbol
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
    field_simp
  exact (mul_le_mul_of_nonneg_right
    (hl _ (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']))
    (sq_nonneg _)).trans_eq he

omit [FiniteDimensional ℝ E] in
theorem reaction_bound [NeZero n] (H : NormalizedSpeed 1 F)
    (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k) (hk : ∀ i, 0 ≤ k t x i)
    (hC : F (k t x) ≤ C) : P.reaction ∈ Icc 0 (n*C^2+n) := by
  constructor
  · exact add_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (P.increasing i).le (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => (P.increasing i).le)
  have ht : ∑ i, P.a i ≤ n := trace_bound H hc hk (by
    simpa using P.speed.scalar_derivative (F := F) 1 (P.diagonal 1))
  refine add_le_add ?_ ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (sq_nonneg C))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hi : k t x i ≤ C :=
    (Finset.single_le_sum (f := k t x) (fun j _ => hk j) (Finset.mem_univ i)).trans
      ((mean H hc hk).trans hC)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hk _) hi 2) (P.increasing _).le

omit [FiniteDimensional ℝ E] in
theorem box_chart : boxAt P.a P.v P.f P.p =
    (∑ i, P.a i * D2 (P.direction i) (F ∘ k t) x) + D P.drift (F ∘ k t) x := by
  have hF : Smooth (F ∘ k t) (P.β P.p) := P.center.symm ▸ P.smooth
  have h : Smooth ((F ∘ k t) ∘ P.β) P.p := by
    filter_upwards [P.regular, P.regular.diff.continuousAt.eventually hF] with z hβ hu
    exact hu.comp z hβ
  have he (i) : D2 (P.v i) P.f P.p = D2 (P.direction i) (F ∘ k t) x +
      D (D2 (P.v i) P.β P.p) (F ∘ k t) x := by
    have hh := (line_second _ h (P.spaceF i)).2
    rw [(line_second (P.v i) P.frame.smoothF EventuallyEq.rfl).2,
      d2_comp _ hF P.regular,P.center] at hh
    exact hh
  unfold boxAt
  simp only [he,mul_add,Finset.sum_add_distrib]
  congr 1
  unfold D drift
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- Derive the scalar equation in the fixed chart from Lemma 2.1. -/
theorem scalar (hl : ∀ d, ‖d‖ = 1 → l ≤ P.symbol d)
    (htrace : P.trace ≤ L) (hb : ‖P.drift‖ ≤ L) (hC : P.reaction ∈ Icc 0 C) :
    Nonempty (ScalarJet n (fun τ z => F (k τ z)) t x l L C) := by
  refine ⟨⟨P.a,P.direction,P.drift,P.reaction,fun i => (P.increasing i).le,
    P.elliptic hl,htrace,hb,hC,P.smooth,?_⟩⟩
  have he : P.f P.p = F (k t x) := by simpa using P.timeF.eq_of_nhds.symm
  have hd := (line_derivative (r := t) P.T P.frame.smoothF.diff).congr_of_eventuallyEq P.timeF
  rw [eq_2_2 P.frame P.speed,P.box_chart,he,add_assoc _ (F _ * _),← mul_add,mul_comm (F _)] at hd
  exact hd

end CoordinateFrame


variable {κ : ℝ → Y → Fin n → ℝ} {y : Y}

/-- One fixed chart with smooth principal normal frames. The coefficients
of the scalar operator are continuous, even if the principal frame is
discontinuous at a multiple eigenvalue. -/
structure Chart (V B E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : (Fin n → ℝ) → ℝ) (κ : ℝ → Y → Fin n → ℝ) (y : Y) where
  φ : E → Y
  center : φ 0 = y
  covers : φ '' Metric.ball 0 (1/2) ∈ 𝓝 y
  continuous : ContinuousOn φ (Metric.closedBall 0 1)
  symbol : ℝ × E → E → ℝ
  trace : ℝ × E → ℝ
  drift : ℝ × E → E
  csymbol : ContinuousOn (fun p : (ℝ × E) × E => symbol p.1 p.2)
    ((Iio 0 ×ˢ Metric.closedBall 0 1) ×ˢ Metric.sphere 0 1)
  ctrace : ContinuousOn trace (Iio 0 ×ˢ Metric.closedBall 0 1)
  cdrift : ContinuousOn drift (Iio 0 ×ˢ Metric.closedBall 0 1)
  frames : ∀ τ < 0, ∀ z ∈ Metric.closedBall 0 1,
    ∃ P : CoordinateFrame V B F (fun r => κ r ∘ φ) τ z,
      P.symbol = symbol (τ,z) ∧ P.trace = trace (τ,z) ∧ P.drift = drift (τ,z)

namespace Chart

variable [Nontrivial E] (A : Chart V B E F κ y)
include A

/-- Uniform local parabolicity on each compact time interval. -/
theorem bounds (hst : s < t) (ht : t < 0) : ∃ l L : ℝ, 0 < l ∧
    ∀ τ ∈ Icc s t, ∀ z ∈ Metric.closedBall 0 1,
      (∀ d, ‖d‖ = 1 → l ≤ A.symbol (τ,z) d) ∧ A.trace (τ,z) ≤ L ∧ ‖A.drift (τ,z)‖ ≤ L := by
  let D := Icc s t ×ˢ Metric.closedBall (0:E) 1
  let S := Metric.sphere (0:E) 1
  have hd : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : D.Nonempty := ⟨(t,0),⟨hst.le,le_rfl⟩,Metric.mem_closedBall_self (by norm_num)⟩
  have hs : S.Nonempty := NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hsub : D ⊆ Iio 0 ×ˢ Metric.closedBall (0:E) 1 :=
    fun p hp => ⟨hp.1.2.trans_lt ht,hp.2⟩
  obtain ⟨⟨⟨τ,z⟩,d⟩,hp,hmin⟩ := (hd.prod (isCompact_sphere _ _)).exists_isMinOn
    (he.prod hs) (A.csymbol.mono (prod_mono hsub (Subset.rfl)))
  obtain ⟨P,hP,_⟩ := A.frames _ (hp.1.1.2.trans_lt ht) _ hp.1.2
  obtain ⟨p,_,htr⟩ := hd.exists_isMaxOn he (A.ctrace.mono hsub)
  obtain ⟨q,_,hb⟩ := hd.exists_isMaxOn he (A.cdrift.mono hsub).norm
  refine ⟨A.symbol (τ,z) d,max (A.trace p) ‖A.drift q‖,?_,?_⟩
  · rw [← hP]
    exact P.symbol_pos (by simpa [S,Metric.mem_sphere] using hp.2)
  intro r hr x hx
  have hm : (r,x) ∈ D := ⟨hr,hx⟩
  refine ⟨?_,(htr hm).trans (le_max_left _ _),(hb hm).trans (le_max_right _ _)⟩
  intro v hv
  exact hmin (show ((r,x),v) ∈ D ×ˢ S from ⟨⟨hr,hx⟩,by simpa [S,Metric.mem_sphere] using hv⟩)

end Chart

/-- In particular, the strong maximum principle applies to (2.2).
Neither an evolution equation nor a quantitative parabolicity estimate
is required as an additional hypothesis here. -/
theorem scalar_equation [NeZero n] [CompactSpace Y] [Nonempty Y] [Nontrivial E]
    (H : NormalizedSpeed 1 F) (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k)
    (hk : ∀ t < 0, ∀ y i, 0 ≤ κ t y i)
    (hw : ContinuousOn (fun p : ℝ × Y => F (κ p.1 p.2)) (Iio 0 ×ˢ univ))
    (hchart : ∀ y, Nonempty (Chart V B E F κ y)) :
    Nonempty (ScalarEquation n E (fun t y => F (κ t y))) := by
  let A (y) := (hchart y).some
  refine ⟨⟨fun y => (A y).φ,fun y => (A y).center,fun y => (A y).covers,
    fun y => (A y).continuous,?_,hw,?_⟩⟩
  · intro τ hτ z
    exact (Finset.sum_nonneg fun i _ => hk _ hτ z i).trans (mean H hc (hk _ hτ z))
  intro s t hst ht
  have hsub : Icc s t ×ˢ (univ : Set Y) ⊆ Iio 0 ×ˢ univ :=
    fun p hp => ⟨hp.1.2.trans_lt ht,hp.2⟩
  obtain ⟨p,_,hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ((nonempty_Icc.mpr hst.le).prod univ_nonempty) (hw.mono hsub)
  refine ⟨n * F (κ p.1 p.2)^2 + n,?_⟩
  intro y
  obtain ⟨l,L,hl,hh⟩ := (A y).bounds hst ht
  refine ⟨l,L,hl,?_⟩
  intro τ hτ x hx
  obtain ⟨P,hs,htr,hb⟩ := (A y).frames _ (hτ.2.trans_lt ht) x hx
  obtain ⟨hs',htr',hb'⟩ := hh _ hτ _ hx
  rw [← hs] at hs'
  rw [← htr] at htr'
  rw [← hb] at hb'
  exact P.scalar hs' htr' hb' (P.reaction_bound H hc
    (hk _ (hτ.2.trans_lt ht) _) (hmax (show (τ,(A y).φ x) ∈ Icc s t ×ˢ univ from ⟨hτ,mem_univ _⟩)))

end geometry


section conclusion

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [Nontrivial E]
    [ConnectedSpace Y] [CompactSpace Y] [NeZero n]
    {F : (Fin n → ℝ) → ℝ} {κ : ℝ → Y → Fin n → ℝ} {P N : ℝ → Y → B}
    {X : Type*} {r : ℝ → X → ℝ} {base : X → Y}

omit [CompactSpace Y] [NeZero n] in
theorem equator_of_flat (hn : 2 ≤ n) {k : Y → Fin n → ℝ} {P N : Y → B}
    (h : PrincipalCharts P N k) (hc : ClosedBoundary P N)
    (hk : ∀ y i, k y i = 0) :
    ∃ e : B, ‖e‖ = 1 ∧ range P = {z : B | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0} := by
  obtain ⟨y⟩ := ‹ConnectedSpace Y›.toNonempty
  have hh : IsLocallyConstant N := by
    simpa using (h.locally_constant hn (fun _ => 0) hk).2
  have he (z) := hh.apply_eq_of_preconnectedSpace z y
  refine ⟨N y,hc.unit_normal _,?_⟩
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨hc.unit _,by rw [← he u]; exact hc.orthogonal _⟩
  rintro ⟨hz,hz'⟩
  exact hc.covers _ hz (fun u => by rw [he u]; exact hz'.ge) ⟨y,hz'⟩

/-- Remark 4.3. On a non-equatorial solution the speed cannot vanish,
by the strong maximum principle applied to (2.2). At a zero principal
curvature, (2.1) contradicts the minimum property. -/
theorem remark_4_3 (hn : 2 ≤ n) (H : NormalizedSpeed 1 F)
    (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k)
    (hk : ∀ t < 0, ∀ y i, 0 ≤ κ t y i)
    (hw : ContinuousOn (fun p : ℝ × Y => F (κ p.1 p.2)) (Iio 0 ×ˢ univ))
    (hchart : ∀ y, Nonempty (Chart V B E F κ y))
    (hneq : ∃ t < 0, PrincipalCharts (P t) (N t) (κ t) ∧ ClosedBoundary (P t) (N t) ∧
      ¬ ∃ e : B, ‖e‖ = 1 ∧ range (P t) = {z : B | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0})
    (hr : ∀ t < 0, ∀ x, 0 ≤ r t x)
    (hdir : ∀ t < 0, ∀ y i, ∃ x, base x = y ∧ r t x = κ t y i)
    (he : ∀ t < 0, ∀ x, r t x = 0 →
      Nonempty (PrincipalJet V B 1 F (fun τ => κ τ ∘ base) r t x)) :
    ∀ t < 0, ∀ y i, 0 < κ t y i := by
  obtain ⟨A⟩ := scalar_equation H hc hk hw hchart
  have hpos : ∃ s < 0, ∃ y, 0 < F (κ s y) := by
    obtain ⟨s,hs,hP,hN,hneq⟩ := hneq
    by_contra! h
    apply hneq
    apply equator_of_flat hn hP hN
    intro y i
    have hu := Finset.single_le_sum (f := κ s y)
      (fun j _ => hk _ hs y j) (Finset.mem_univ i)
    exact le_antisymm (hu.trans ((mean H hc (hk _ hs y)).trans (h s hs y))) (hk _ hs y i)
  intro t ht y i
  have hf := A.positive hpos ht y
  refine (hk t ht y i).lt_of_ne fun hz => ?_
  obtain ⟨x,rfl,hx⟩ := hdir t ht y i
  have h0 := hx.trans hz.symm
  obtain ⟨P⟩ := (he _ ht _ h0).some.evolution
  exact at_zero (κ := fun τ => κ τ ∘ base) (x := x) H hc ht (hk _ ht _) hr hf h0 P

end conclusion

end AncientSphere.Strict


namespace AncientSphere

open Pinching Variation

variable {V B E Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [TopologicalSpace Y] [ConnectedSpace Y] [CompactSpace Y]
    [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → ℝ} {κ : ℝ → Y → Fin n → ℝ}
    {P N : ℝ → Y → B} {r : ℝ → X → ℝ} {base : X → Y}

/-- The conclusion of Theorem 4.1 for convex ancient solutions under the
speed assumptions of Remark 4.3. The direction space X projects to the
hypersurface Y by the map base. -/
theorem remark_4_3 (hn : 2 ≤ n) (H : NormalizedSpeed 1 F)
    (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k)
    (hk : ∀ t < 0, ∀ y i, 0 ≤ κ t y i)
    (hw : ContinuousOn (fun p : ℝ × Y => F (κ p.1 p.2)) (Iio 0 ×ˢ univ))
    (hchart : ∀ y, Nonempty (Strict.Chart V B E F κ y))
    (hp : ∀ t < 0, PrincipalCharts (P t) (N t) (κ t))
    (hb : ∀ t < 0, ClosedBoundary (P t) (N t))
    (hbase : Continuous base)
    (hr : ∀ t < 0, ∀ x, 0 ≤ r t x)
    (hr' : ∀ t < 0, ∀ x, r t x ≤ ∑ i, κ t (base x) i)
    (hrc : ContinuousOn (fun p : ℝ × X => r p.1 p.2) (Iio 0 ×ˢ univ))
    (hdir : ∀ t < 0, ∀ y i, ∃ x, base x = y ∧ r t x = κ t y i)
    (he : ∀ t < 0, ∀ x, (∀ z, base z = base x → r t x ≤ r t z) →
      Nonempty (PrincipalJet V B 1 F (fun τ => κ τ ∘ base) r t x))
    {t : ℝ} (ht : t < 0) :
    ∃ e : B, ‖e‖ = 1 ∧ ∃ c ∈ Ico (0 : ℝ) 1,
      range (P t) = {z : B | ‖z‖ = 1 ∧ ⟪z,e⟫ = c} := by
  by_cases heq : ∃ e : B, ‖e‖ = 1 ∧ range (P t) = {z : B | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}
  · obtain ⟨e,he,heq⟩ := heq
    exact ⟨e,he,0,⟨le_rfl,one_pos⟩,heq⟩
  have hpos := Strict.remark_4_3 (P := P) (N := N) hn H hc hk hw hchart
    ⟨t,ht,hp _ ht,hb _ ht,heq⟩ hr hdir
    (fun s hs x hx => he _ hs x fun z _ => hx.le.trans (hr _ hs z))
  choose lift hl using fun y => (hdir _ ht y 0).imp fun _ h => h.1
  let k := fun s => κ s ∘ base
  have hK : k t ∘ lift = κ t := by ext y; simp [k,hl]
  have hdir' : ∀ s < 0, ∀ x i, ∃ z, k s z = k s x ∧ r s z = k s x i := by
    intro s hs x i
    obtain ⟨z,hz,hz'⟩ := hdir s hs (base x) i
    exact ⟨z,by simp [k,hz],hz'⟩
  have hF : ContinuousOn (fun p : ℝ × X => F (k p.1 p.2)) (Iio 0 ×ˢ univ) :=
    hw.comp ((continuous_fst.prodMk (hbase.comp continuous_snd)).continuousOn)
      fun _ h => ⟨h.1,mem_univ _⟩
  have hF' (s) (hs : s < 0) (x) : 0 < F (k s x) := H.positive _ (hpos _ hs _)
  have he' : ContinuousOn (fun p : ℝ × X => error 1 F k r p.1 p.2) (Iio 0 ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_const.sub (hrc.div hF fun p h => (hF' _ h.1 _).ne'))
  refine theorem_4_1 (V := V) (E := B) hn H (k := k) (fun s hs x => hpos _ hs (base x))
    hr hr' hdir' (c := 0) le_rfl (by norm_num) he' ?_ ht lift (hK.symm ▸ hp _ ht) (hb _ ht)
  intro s hs x hm
  apply he _ hs x
  intro z hz
  have hv := hm z
  have heq' : k s z = k s x := by simp [k,hz]
  simp only [error,heq',one_mul,sub_le_sub_iff_left] at hv
  exact (div_le_div_iff_of_pos_right (hF' _ hs x)).mp hv

end AncientSphere

