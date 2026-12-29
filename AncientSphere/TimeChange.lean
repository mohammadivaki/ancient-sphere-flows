module

public import AncientSphere.Homogeneous
public import AncientSphere.Speed

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Pinching Variation Variation.Spectrum
open scoped ContDiff

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {σ a t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {k : ℝ → X → Fin n → ℝ} {h : ℝ → X → ℝ} {x : X}

namespace TimeChange

def speed (a : ℝ) (F : (Fin n → ℝ) → ℝ) (d : Fin n → ℝ) := a * F d
def atTime {Z : Type*} (a : ℝ) (g : ℝ → Z) (t : ℝ) := g (a*t)

theorem normalized [NeZero n] (hF : Speed F)
    (hs : σ = 1 ∨ σ = -1)
    (hh : ∀ d, (∀ i, 0 < d i) → ∀ r : ℝ, 0 < r → F (r • d) = r * F d)
    (hc : ConvexOn ℝ {d | ∀ i, 0 < d i} (fun d => σ * F d)) :
    ∃ a : ℝ, 0 < a ∧ NormalizedSpeed σ (speed a F) := by
  let a := (n : ℝ) / F 1
  have hp := hF.pos 1 (fun _ => one_pos)
  have ha : 0 < a := div_pos (by exact_mod_cast NeZero.pos n) hp
  refine ⟨a,ha,hs,fun d hd => mul_pos ha (hF.pos d hd),div_mul_cancel₀ _ hp.ne',?_,?_,?_⟩
  · intro d hd r hr
    rw [speed,speed,hh _ hd _ hr,mul_left_comm]
  · intro d _ e
    rw [speed,speed,hF.symmetric]
  · simpa only [speed,smul_eq_mul,mul_left_comm σ a] using hc.smul ha.le

theorem increasing (ha : 0 < a) {d : Fin n → ℝ} (hm : IncreasingAt F d) :
    IncreasingAt (speed a F) d := by
  intro i
  have hi := hm i
  have hd := differentiableAt_of_deriv_ne_zero hi.ne'
  unfold speed
  rw [deriv_const_mul _ hd]
  exact mul_pos ha hi

theorem factor_error (ha : 0 < a) :
    error σ (speed a F) (atTime a k) (atTime a h) t x =
      (error σ F k h (a*t) x + σ * ((a-1)/n)) / a := by
  unfold error speed atTime
  rw [div_mul_eq_div_div_swap,eq_div_iff ha.ne']
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ ha.ne']
  simp only [div_eq_mul_inv]
  ring

/-- Change the time coordinate of a principal frame at a spatial extremum.
Only the time vector and the speed change. -/
def jet (a : ℝ) (Q : SpectralJet V E F k h (a*t) x) :
    SpectralJet V E (speed a F) (atTime a k) (atTime a h) t x where
  X := Q.X
  N := Q.N
  x := Q.x
  T := a • Q.T
  v := Q.v
  f := fun z => a * Q.f z
  h := Q.h
  S := fun B => a * Q.S B
  j := Q.j
  γ := Q.γ
  center := Q.center
  frame := by
    have H := Q.frame
    refine ⟨H.smoothX,H.smoothN,?_,H.smoothH,H.normal,H.radial,H.tangent,H.orthogonal,
      H.sphere,?_,H.gauss,H.weingarten,H.rayleigh⟩
    · exact H.smoothF.mono fun _ hz => contDiffAt_const.mul hz
    · filter_upwards [H.velocity] with z hz
      rw [D,map_smul,← D,hz,mul_smul]
  formula := by
    have R := Q.formula
    refine ⟨R.smooth.mono (fun _ hz => contDiffAt_const.mul hz),?_,?_⟩
    · obtain ⟨U,hU,hR⟩ := R.invariant
      exact ⟨U,hU,fun B hB u hu h => congrArg (a * ·) (hR B hB u hu h)⟩
    · exact R.evaluate.mono fun B hB h U d he => congrArg (a * ·) (hB h U d he)
  represent := Q.represent.mono fun _ hz => congrArg (a * ·) hz
  timeH := by
    have hc : Tendsto (fun s : ℝ => a*s) (𝓝 t) (𝓝 (a*t)) :=
      (continuous_const.mul continuous_id).tendsto t
    filter_upwards [hc.eventually Q.timeH] with s hs
    change h (a*s) x = _
    rw [hs,smul_smul,sub_mul,mul_comm s a,mul_comm t a]
  timeF := by
    have hc : Tendsto (fun s : ℝ => a*s) (𝓝 t) (𝓝 (a*t)) :=
      (continuous_const.mul continuous_id).tendsto t
    filter_upwards [hc.eventually Q.timeF] with s hs
    change a * F (k (a*s) x) = _
    rw [hs,smul_smul,sub_mul,mul_comm s a,mul_comm t a]
  spaceH := Q.spaceH
  spaceF := fun i => (Q.spaceF i).mono fun _ hz => congrArg (a * ·) hz

end TimeChange


open TimeChange

variable [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y] [NeZero n]

/-- Theorem 4.1 before normalizing the speed. We change time by the
constant n/F(1), apply the pinching argument and return to the original
parameter. -/
theorem theorem_4_1_original_time (hn : 2 ≤ n) {σ : ℝ}
    (hF : Speed F) (hsign : σ = 1 ∨ σ = -1)
    (hhom : ∀ d, (∀ i, 0 < d i) → ∀ r : ℝ, 0 < r → F (r • d) = r * F d)
    (hconv : ConvexOn ℝ {d | ∀ i, 0 < d i} (fun d => σ * F d))
    (hm : ∀ k, (∀ i, 0 < k i) → IncreasingAt F k)
    {k : ℝ → X → Fin n → ℝ} {h : ℝ → X → ℝ}
    (hk : ∀ t < 0, ∀ x i, 0 < k t x i) (hh : ∀ t < 0, ∀ x, 0 ≤ h t x)
    (hH : ∀ t < 0, ∀ x, h t x ≤ ∑ i, k t x i)
    (hdir : ∀ t < 0, ∀ x i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : σ = -1 → ∀ t < 0, ∀ x, ∑ i, k t x i ≤ c * F (k t x))
    (hcont : ContinuousOn (fun p : ℝ × X => error σ F k h p.1 p.2) (Iio 0 ×ˢ Set.univ))
    (he : ∀ t < 0, ∀ x, (∀ y, error σ F k h t y ≤ error σ F k h t x) →
      Nonempty (SpectralJet V E F k h t x))
    (lift : Y → X) {P N : ℝ → Y → E}
    (hchart : ∀ t < 0, PrincipalCharts (P t) (N t) (k t ∘ lift))
    (hclosed : ∀ t < 0, ClosedBoundary (P t) (N t))
    (hs : ∀ t < 0, ∀ y, DifferentiableAt ℝ (fun s => F (k s (lift y))) t)
    (hN : ∀ t < 0, ∀ y, DifferentiableAt ℝ (fun s => N s y) t)
    (hv : ∀ t < 0, ∀ y, HasDerivAt (fun s => P s y) (F (k t (lift y)) • N t y) t) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  obtain ⟨a,ha,H⟩ := normalized hF hsign hhom hconv
  have neg (t : ℝ) (ht : t < 0) : a*t < 0 := mul_neg_of_pos_of_neg ha ht
  have inc : ∀ d, (∀ i, 0 < d i) → IncreasingAt (speed a F) d :=
    fun d hd => increasing ha (hm d hd)
  have bd (hσ : σ = -1) (t : ℝ) (ht : t < 0) (x : X) :
      ∑ i, atTime a k t x i ≤ (c / a) * speed a F (atTime a k t x) := by
    rw [speed,← mul_assoc,div_mul_cancel₀ _ ha.ne']
    exact hb hσ _ (neg t ht) x
  have cont : ContinuousOn
      (fun p : ℝ × X => error σ (speed a F) (atTime a k) (atTime a h) p.1 p.2)
      (Iio 0 ×ˢ univ) := by
    simp_rw [factor_error ha]
    have hc' : ContinuousOn (fun p : ℝ × X => error σ F k h (a*p.1) p.2) (Iio 0 ×ˢ univ) :=
      hcont.comp (f := fun p : ℝ × X => (a*p.1,p.2)) (by fun_prop)
        (fun p hp => ⟨neg _ hp.1,mem_univ _⟩)
    exact (hc'.add continuousOn_const).div_const _
  have extm (t : ℝ) (ht : t < 0) (x : X) (hmax : ∀ y, error σ (speed a F) (atTime a k)
      (atTime a h) t y ≤ error σ (speed a F) (atTime a k) (atTime a h) t x) :
      Nonempty (SpectralJet V E (speed a F) (atTime a k) (atTime a h) t x) := by
    refine (he _ (neg t ht) x ?_).map (jet a)
    intro y
    specialize hmax y
    rwa [factor_error ha,factor_error ha,div_le_div_iff_of_pos_right ha,
      add_le_add_iff_right] at hmax
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have motion (t : ℝ) (ht : t < 0) (y : Y) :
      HasDerivAt (fun s => atTime a P s y)
        (speed a F (atTime a k t (lift y)) • atTime a N t y) t := by
    simpa only [atTime,speed,mul_smul,Function.comp_def] using
      (hv _ (neg _ ht) y).scomp t (hd t)
  obtain ⟨e,he',b,hb',hsph⟩ := theorem_4_1_family hn H inc
    (fun t ht => hk _ (neg t ht)) (fun t ht => hh _ (neg t ht))
    (fun t ht => hH _ (neg t ht)) (fun t ht => hdir _ (neg t ht))
    (div_nonneg hc ha.le) bd cont extm lift (P := atTime a P) (N := atTime a N)
    (fun t ht => hchart _ (neg t ht)) (fun t ht => hclosed _ (neg t ht))
    (fun t ht y => ((hs _ (neg t ht) y).comp t (hd t).differentiableAt).const_mul a)
    (fun t ht y => (hN _ (neg t ht) y).comp t (hd t).differentiableAt) motion
  have neg' (t : ℝ) (ht : t < 0) : t/a < 0 := div_neg_of_neg_of_pos ht ha
  refine ⟨e,he',fun t => b (t/a),?_,?_⟩
  · intro s hs' t ht' hst
    exact hb' (neg' _ hs') (neg' _ ht') ((div_lt_div_iff_of_pos_right ha).mpr hst)
  · intro t ht
    simpa only [atTime,mul_div_cancel₀ _ ha.ne'] using hsph (t/a) (neg' _ ht)

end AncientSphere

