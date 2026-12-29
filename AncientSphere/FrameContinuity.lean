module

public import AncientSphere.BundleFrame

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Bundle
variable {n : ℕ} [NeZero n] {J L J' L' : D n →L[ℝ] E} {k k' : Fin n → ℝ}

/-- Select a direction orthogonal to the first i principal directions of one
frame and the last n-i-1 of the other, in their respective metrics. -/
theorem Frame.crossing (A : Frame J L k) (B : Frame J' L' k')
    (hk : Monotone k) (hk' : Monotone k') (i : Fin n) :
    ∃ v : D n, ‖v‖ = 1 ∧ k i ≤ curvature J L v ∧ curvature J' L' v ≤ k' i := by
  let R : D n →ₗ[ℝ] ({j : Fin n // j ≠ i} → ℝ) :=
    LinearMap.pi fun j => if j.val < i then
      (innerₗ E (J (A.u j.val))).comp J.toLinearMap else
      (innerₗ E (J' (B.u j.val))).comp J'.toLinearMap
  have he : LinearMap.ker R ≠ ⊥ := by
    intro hker
    have hc := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
    rw [Module.finrank_pi,Fintype.card_subtype_compl (fun j => j = i),
      Fintype.card_subtype_eq,Fintype.card_fin] at hc
    simp only [D,finrank_euclideanSpace_fin] at hc
    have := NeZero.pos n
    omega
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have hp := norm_pos_iff.mpr hn
  have h₁ := norm_pos_iff.mpr (show J v ≠ 0 from fun e => hn (A.injective (e.trans (map_zero J).symm)))
  have h₂ := norm_pos_iff.mpr (show J' v ≠ 0 from fun e => hn (B.injective (e.trans (map_zero J').symm)))
  refine ⟨‖v‖⁻¹ • v,by simp [norm_smul,hp.ne'],?_⟩
  rw [curvature_smul (inv_ne_zero hp.ne'),curvature_smul (inv_ne_zero hp.ne'),
    curvature,curvature,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
    A.numerator,B.numerator,← A.sum_sq,← B.sum_sq,Finset.mul_sum,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rcases lt_or_ge j i with hj | hj
    · have h := congrFun (LinearMap.mem_ker.mp hv) ⟨j,hj.ne⟩
      have hh : ⟪J (A.u j), J v⟫ = 0 := by simpa [R,hj] using h
      rw [real_inner_comm,hh]; simp
    exact mul_le_mul_of_nonneg_right (hk hj) (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro j _
    rcases le_or_gt j i with hj | hj
    · exact mul_le_mul_of_nonneg_right (hk' hj) (sq_nonneg _)
    have h := congrFun (LinearMap.mem_ker.mp hv) ⟨j,hj.ne'⟩
    have hh : ⟪J' (B.u j), J' v⟫ = 0 := by simpa [R,not_lt.mpr hj.le] using h
    rw [real_inner_comm,hh]; simp

variable {Y : Type*} [TopologicalSpace Y]

theorem continuous_curvatures {s : Set Y} {J L : Y → D n →L[ℝ] E} {k : Y → Fin n → ℝ}
    (hj : ContinuousOn J s) (hl : ContinuousOn L s) (hin : ∀ y ∈ s, Function.Injective (J y))
    (hf : ∀ y ∈ s, Nonempty (Frame (J y) (L y) (k y))) (ho : ∀ y ∈ s, Monotone (k y)) :
    ContinuousOn k s := by
  rw [continuousOn_iff_continuous_domRestrict] at hj hl ⊢
  let Q := fun y : s => curvature (J y) (L y)
  rw [continuous_iff_continuousAt]
  intro y
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∀ᶠ z in 𝓝 y, ∀ v ∈ Metric.sphere (0 : D n) 1, |Q z v - Q y v| < ε := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖v‖ = 1 by simpa using hv]; norm_num)
    have hjv : J y v ≠ 0 := fun h => hn (hin _ y.property (h.trans (map_zero _).symm))
    have hne : ‖J y v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hjv)
    have hc : ContinuousAt (fun z : s × D n => |Q z.1 z.2 - Q y z.2|) (y,v) := by
      have ha := (hj.comp continuous_fst).continuousAt (x := (y,v))
      have hb := (hl.comp continuous_fst).continuousAt (x := (y,v))
      unfold Q curvature
      apply ContinuousAt.abs
      apply ContinuousAt.sub
      · exact ((hb.clm_apply continuousAt_snd).inner
          (ha.clm_apply continuousAt_snd)).neg.div ((ha.clm_apply continuousAt_snd).norm.pow 2) hne
      · fun_prop (disch := exact hne)
    exact hc.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hu] with z hz
  obtain ⟨A⟩ := hf _ y.property
  obtain ⟨B⟩ := hf _ z.property
  obtain ⟨v,hv,hv₁,hv₂⟩ := A.crossing B (ho _ y.property) (ho _ z.property) i
  obtain ⟨w,hw,hw₁,hw₂⟩ := B.crossing A (ho _ z.property) (ho _ y.property) i
  have h₁ := (abs_lt.mp (hz v (by simpa using hv))).1
  have h₂ := (abs_lt.mp (hz w (by simpa using hw))).2
  change dist (k z.val i) (k y.val i) < ε
  rw [Real.dist_eq,abs_lt]
  unfold Q at h₁ h₂
  constructor <;> linarith

end Bundle
end AncientSphere
