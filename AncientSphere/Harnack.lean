import HarnackFlows.Harnack.PrincipalSpeed

/-!
# Proposition 3.4

The shifted Harnack estimate follows from the principal curvature formulation
of the space form theorem of Bryan, Ivaki and Scheuer. Taking arbitrary starting
times gives the ancient estimate. Averaging the cyclic permutations of the
principal curvatures gives the bound for the mean curvature.
-/

open Filter Set Topology
open TauCeti TauCeti.Manifold HarnackFlows VectorField
open scoped ContDiff Manifold

noncomputable section

namespace AncientSphere.Harnack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [T2Space N] [IsManifold IN ∞ N]
  (gN : ContMDiffNondegenerateMetric (I := IN) (M := N)) {n : ℕ}

def weight : UnitWeight gN where
  value := fun _ => 1
  pos _ _ := one_pos
  smooth _ _ := ⟨fun _ => 1,contMDiffAt_const,Eventually.of_forall fun _ _ => rfl⟩
  invariant _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- An ancient solution restricted to each translated finite interval. The
functions `f`, `G` and `A` denote the geometric speed, the inverse second
fundamental form applied to its differential twice, and the mean curvature. -/
def Ancient (F : PrincipalSpeed n) (f G A : M → ℝ → ℝ) : Prop :=
  ∀ s : ℝ, s < 0 → ∃ D : Hypersurface I M gN, D.T = -s ∧ D.σ = 1 ∧
    D.PrincipalFlow F 1 (fun _ => 1) (fun _ => 0) (weight gN) ∧
    ∀ y t, t ∈ Ioo s 0 →
      D.f y (t - s) = f y t ∧ D.gradientTerm y (t - s) = G y t ∧
      D.mean y (t - s) = A y t

variable {I gN} {F : PrincipalSpeed n} {f G A : M → ℝ → ℝ}
  {t s : ℝ} (h : Ancient I gN F f G A)

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [T2Space N] in
private theorem time_deriv {D : Hypersurface I M gN} {y : M}
    (ht : t - s ∈ Ioo 0 D.T) (he : ∀ᶠ u in 𝓝 t, D.f y (u - s) = f y u) :
    HasDerivAt (f y) (deriv (D.f y) (t - s)) t := by
  have hd : DifferentiableAt ℝ (D.f y) (t - s) :=
    ((D.hf_sm (y,t-s) ht).comp (t-s)
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.differentiableAt (by simp)
  have he' := hd.hasDerivAt.comp t ((hasDerivAt_id' t).sub_const s)
  rw [mul_one] at he'
  exact he'.congr_of_eventuallyEq (he.mono fun _ hu => hu.symm)

private theorem mean_estimate [NeZero n] (hF : ConvexOn ℝ (posCone n) F.Φ)
    {k : Fin n → ℝ} (hk : k ∈ posCone n) :
    F.Φ 1 / n * (∑ i, k i) ≤ F.Φ k := by
  let p : Fin n → Fin n → ℝ := fun j => k ∘ Equiv.addRight j
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsum : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hn.ne']
  have hmean : ∑ j : Fin n, (n : ℝ)⁻¹ • p j = ((n : ℝ)⁻¹ * ∑ i, k i) • (1 : Fin n → ℝ) := by
    ext i
    simp only [Finset.sum_apply, p, Function.comp_apply,
      Equiv.coe_addRight, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft i) k
  have hj := hF.map_sum_le (p := p) (fun _ _ => (inv_pos.mpr hn).le) hsum
    (fun j _ i => hk _)
  have hp : 0 < (n : ℝ)⁻¹ * ∑ i, k i := mul_pos (inv_pos.mpr hn)
    (Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty)
  rw [hmean, F.hom 1 (fun _ => one_pos) _ hp] at hj
  have he : ∀ j, F.Φ (p j) = F.Φ k := fun j => F.symmetric k hk (Equiv.addRight j)
  simp only [he, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hj
  field_simp at hj ⊢
  linarith

include h

omit [BoundarylessManifold I M] in
theorem Ancient.differentiable (y : M) (ht : t < 0) : DifferentiableAt ℝ (f y) t := by
  obtain ⟨D,hT,_,_,he⟩ := h (t - 1) (by linarith)
  have hi : t ∈ Ioo (t - 1) 0 := ⟨by linarith,ht⟩
  exact (time_deriv (D := D) (s := t-1) ⟨by linarith,by linarith⟩
    ((isOpen_Ioo.eventually_mem hi).mono fun u hu => (he y u hu).1)).differentiableAt

omit [BoundarylessManifold I M] in
/-- In a principal orthonormal frame the inverse second fundamental form
has diagonal entries 1/κᵢ. These are the coefficients of the gradient
term in Proposition 3.4. -/
theorem Ancient.gradient_principal (y : M) (ht : t < 0) :
    ∃ (e : Module.Basis (Fin n) ℝ (TangentSpace I y)) (κ : Fin n → ℝ),
      (∀ i, 0 < κ i) ∧ f y t = F.Φ κ ∧ A y t = ∑ i, κ i ∧
        G y t = ∑ i, (mvfderiv I (fun z => f z t) y (e i)) ^ 2 / κ i := by
  obtain ⟨D,hT,_,hf,he⟩ := h (t - 1) (by linarith)
  have hi : t ∈ Ioo (t - 1) 0 := ⟨by linarith,ht⟩
  let q := (y,t - (t - 1))
  have hq : q.2 ∈ Ioo 0 D.T := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  obtain ⟨e,κ,hk,ho,hw⟩ := D.frame hf.dimension hq
  have hv := D.speed_eq hq (hf.equation q hq e κ hk ho hw)
  simp [weight,realSgn] at hv
  refine ⟨e,κ,hk,(he y t hi).1.symm.trans hv,
    (he y t hi).2.2.symm.trans (D.mean_eq (q := q) e κ hw),?_⟩
  let V := D.V y q.2
  have hc (i) : D.first q (e i) V = e.repr V i := by
    conv_lhs => rw [← e.sum_repr V]
    rw [map_sum]
    simp [map_smul,ho]
  have hgrad (i) : mvfderiv I (fun z => f z t) y (e i) = κ i * e.repr V i := by
    have hu : (fun z => f z t) = fun z => D.f z q.2 :=
      funext fun z => (he z t hi).1.symm
    rw [hu,← D.V_gradient hq,D.second_symm hq,← D.first_W hq,hw,
      map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
    exact congrArg (κ i * ·) (hc i)
  rw [← (he y t hi).2.1]
  change D.second q V V = _
  conv_lhs => rhs; rw [← e.sum_repr V]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,D.second_symm hq,← D.first_W hq,hw,
    map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,hc,hgrad]
  have := hk i
  field_simp

omit [BoundarylessManifold I M] in
theorem Ancient.gradient_nonneg (y : M) (ht : t < 0) : 0 ≤ G y t := by
  obtain ⟨e,κ,hk,_,_,hg⟩ := h.gradient_principal y ht
  rw [hg]
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hk i).le

omit [BoundarylessManifold I M] in
theorem Ancient.speed_lower [NeZero n] (hF : ConvexOn ℝ (posCone n) F.Φ)
    (y : M) (ht : t < 0) : F.Φ 1 / n * A y t ≤ f y t := by
  obtain ⟨_,κ,hk,hf,ha,_⟩ := h.gradient_principal y ht
  rw [ha,hf]
  exact mean_estimate hF hk


variable [CompactSpace M] (hc : HasConstSectCurv gN 1) (hF : ConvexOn ℝ (posCone n) F.Φ)
include hc hF

/-- The space form Harnack estimate, translated to the time interval (s,0). -/
theorem Ancient.shifted_weak (y : M) (ht : t < 0) (hs : s < t) :
    0 ≤ deriv (f y) t - G y t + 1 / (2 * (t - s)) * f y t := by
  obtain ⟨D,hT,hσ,hf,he⟩ := h s (hs.trans ht)
  have hi : t ∈ Ioo s 0 := ⟨hs,ht⟩
  have ht' : t - s ∈ Ioo 0 D.T := ⟨by linarith, by linarith⟩
  have hd := time_deriv ht' ((isOpen_Ioo.eventually_mem hi).mono fun u hu => (he y u hu).1)
  have hi' := Hypersurface.theorem_1_7_principal hf hc one_pos le_rfl hF
    (Or.inl hσ) y (t - s) ht'
  rw [← hd.deriv,(he y t hi).2.1,(he y t hi).1,one_add_one_eq_two] at hi'
  exact hi'

/-- The strict estimate used from [9, Theorem 1]. For an ancient solution
we can start the weak estimate at an earlier time to obtain strictness. -/
theorem Ancient.shifted (y : M) (ht : t < 0) (hs : s < t) :
    0 < deriv (f y) t - G y t + 1 / (2 * (t - s)) * f y t := by
  obtain ⟨D,hT,_,hf,he⟩ := h s (hs.trans ht)
  let q := (y,t-s)
  have hq : q.2 ∈ Ioo 0 D.T := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  obtain ⟨e,κ,hk,ho,hw⟩ := D.frame hf.dimension hq
  have hv := D.speed_eq hq (hf.equation q hq e κ hk ho hw)
  simp [weight,realSgn] at hv
  have hp : 0 < f y t := by
    rw [← (he y t ⟨hs,ht⟩).1]
    change 0 < D.f q.1 q.2
    rw [hv]
    exact F.pos κ hk
  apply lt_of_le_of_lt (h.shifted_weak hc hF y ht (show s - 1 < t by linarith))
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (one_div_lt_one_div_of_lt (by linarith) (by linarith)) hp) _

/-- Proposition 3.4, first assertion. The starting time tends to minus infinity. -/
theorem Ancient.harnack (y : M) (ht : t < 0) :
    0 ≤ deriv (f y) t - G y t := by
  have he : ∀ᶠ u in atTop, 0 ≤ deriv (f y) t - G y t + (1 / (2 * u)) * f y t := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hu' := h.shifted hc hF y ht (show t - u < t by linarith)
    rw [sub_sub_cancel] at hu'
    exact hu'.le
  have hdiv : Tendsto (fun u : ℝ => 1 / (2 * u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hl := tendsto_const_nhds (x := deriv (f y) t - G y t) |>.add (hdiv.mul_const (f y t))
  simpa using ge_of_tendsto hl he

theorem Ancient.speed_mono (y : M) : MonotoneOn (f y) (Iio 0) := by
  have hd : DifferentiableOn ℝ (f y) (Iio 0) :=
    fun _ ht => (h.differentiable y ht).differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Iio _) hd.continuousOn (hd.mono interior_subset) ?_
  intro t ht
  exact (h.gradient_nonneg y (interior_subset ht)).trans
    (sub_nonneg.mp (h.harnack hc hF y (interior_subset ht)))

theorem Ancient.mean_le [NeZero n] {t₀ : ℝ} (y : M) (ht₀ : t₀ < 0) (ht : t ≤ t₀) :
    A y t ≤ (n : ℝ) / F.Φ 1 * f y t₀ := by
  have hest := (h.speed_lower hF y (ht.trans_lt ht₀)).trans
    (h.speed_mono hc hF y (ht.trans_lt ht₀) ht₀ ht)
  have hp := F.pos 1 (fun _ => one_pos)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  field_simp at hest ⊢
  linarith

/-- Proposition 3.4, second assertion. The bound depends only on the chosen slice. -/
theorem Ancient.mean_bound [NeZero n] [Nonempty M] {t₀ : ℝ} (ht₀ : t₀ < 0) :
    ∃ z : M, ∀ y : M, ∀ t ≤ t₀, A y t ≤ (n : ℝ) / F.Φ 1 * f z t₀ := by
  obtain ⟨D,hT,_,_,he⟩ := h (t₀ - 1) (by linarith)
  have hcont : Continuous (fun y => f y t₀) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hi : t₀ ∈ Ioo (t₀ - 1) 0 := ⟨by linarith,ht₀⟩
    have hd : t₀ - (t₀-1) ∈ Ioo 0 D.T := ⟨by linarith,by linarith⟩
    have hd' : ContinuousAt (fun z => D.f z (t₀ - (t₀ - 1))) y :=
      (D.hf_sm (y,t₀ - (t₀ - 1)) hd).continuousAt.comp (f := fun z => (z,t₀ - (t₀ - 1)))
        (continuous_id.prodMk continuous_const).continuousAt
    simpa only [fun z => (he z t₀ hi).1] using hd'
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  refine ⟨z, fun y t ht => (h.mean_le hc hF y ht₀ ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hz (mem_univ y)) (div_nonneg (Nat.cast_nonneg _)
    (F.pos 1 (fun _ => one_pos)).le)

/-- Proposition 3.4, with the time parameter t₀ > 0 of the paper. -/
theorem proposition_3_4 [NeZero n] [Nonempty M] :
    (∀ y : M, ∀ t < 0, 0 ≤ deriv (f y) t - G y t) ∧
    ∀ t₀ : ℝ, 0 < t₀ → ∃ z : M, ∀ y : M, ∀ t ≤ -t₀, A y t ≤ (n : ℝ) / F.Φ 1 * f z (-t₀) :=
  ⟨fun y _ ht => h.harnack hc hF y ht,
   fun _ ht₀ => h.mean_bound hc hF (neg_neg_of_pos ht₀)⟩

end AncientSphere.Harnack

