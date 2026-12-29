module

public import AncientSphere.MixedSpectrum
public import AncientSphere.SpectralDerivative

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph
open Real
variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a b d B t y z : ℝ} {e x : E}
  {u : Solution F e a b} [FiniteDimensional ℝ E]

variable [NeZero n] {C : ℝ}

/-- Bounds for the mixed forms on the entire cylinder in (6.3).
The upper height may exceed π/2 off the reflected cap. -/
structure HeightControl (u : Solution F e a b) (d C : ℝ) : Prop where
  lower : 0 < d
  pos : 0 < C
  bound : ∀ t ∈ Icc a b, ∀ x ∈ equator e, ∀ v, direction e x v →
    ∀ y ∈ Icc d (u.r t x), ∀ z ∈ Icc d (u.r t x),
    mixedCurvature (u.r t) x (u.g t x) y v ≤ C ∧
    normalCurvature (u.r t) x (u.g t x) v ≤ C * mixedCurvature (u.r t) x (u.g t x) y v ∧
    |mixedCurvature (u.r t) x (u.g t x) y v - mixedCurvature (u.r t) x (u.g t x) z v| ≤
      C * |y-z| ∧ slopeFactor y (u.g t x) ≤ C ∧
    |slopeFactor y (u.g t x) - slopeFactor z (u.g t x)| ≤ C * |y-z|

namespace HeightControl

variable (q : HeightControl u d C) (ht : t ∈ Icc a b) (hx : x ∈ equator e)
include q ht hx

omit [NeZero n] in
theorem spectral (hy : y ∈ Icc d (u.r t x)) :
    spectrum e x (mixedCurvature (u.r t) x (u.g t x) y) (u.mixedK t x y) :=
  u.mixed_spectrum ht hx (sin_pos_of_pos_of_lt_pi (q.lower.trans_le hy.1)
    (hy.2.trans_lt (u.radius t ht x hx).2))

omit [NeZero n] in
theorem compare (hy : y ∈ Icc d (u.r t x)) (hz : z ∈ Icc d (u.r t x)) (i : Fin n) :
    u.mixedK t x y i ≤ u.mixedK t x z i + C * |y-z| := by
  obtain ⟨U,hU,hk⟩ := (q.spectral ht hx hz i).1
  obtain ⟨v,hv,hn,hle⟩ := (q.spectral ht hx hy i).2 U hU
  have hh := q.bound _ ht _ hx v ⟨⟨hn,(hU.2 _ hv).1⟩,(hU.2 _ hv).2⟩ _ hy _ hz
  linarith only [hle,hk _ hv hn,(abs_le.mp hh.2.2.1).2]

omit [NeZero n] in
theorem variation (hy : y ∈ Icc d (u.r t x)) (hz : z ∈ Icc d (u.r t x)) :
    ‖u.mixedK t x z - u.mixedK t x y‖ ≤ C * ‖z-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg q.pos.le (norm_nonneg _))).mpr
  intro i
  have h₁ := q.compare ht hx hy hz i
  rw [abs_sub_comm] at h₁
  rw [Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [h₁,q.compare ht hx hz hy i]

omit [NeZero n] in
theorem range (hy : y ∈ Icc d (u.r t x)) (i : Fin n) :
    u.k t x i ≤ C * u.mixedK t x y i ∧ u.mixedK t x y i ≤ C := by
  have hs := q.spectral ht hx hy i
  obtain ⟨U,hU,hk⟩ := hs.1
  obtain ⟨v,hv,hn,hle⟩ := (u.curv t ht x hx i).2 U hU
  have hh := q.bound _ ht _ hx v ⟨⟨hn,(hU.2 _ hv).1⟩,(hU.2 _ hv).2⟩ _ hy _ hy
  obtain ⟨w,hw,hn',hw'⟩ := hs.2 U hU
  exact ⟨hle.trans (hh.2.1.trans (mul_le_mul_of_nonneg_left (hk _ hv hn) q.pos.le)),
    hw'.trans (q.bound _ ht _ hx w ⟨⟨hn',(hU.2 _ hw).1⟩,(hU.2 _ hw).2⟩ _ hy _ hy).1⟩

omit [NeZero n] in
theorem nonneg (hy : y ∈ Icc d (u.r t x)) : 0 ≤ u.mixedK t x y :=
  fun i => nonneg_of_mul_nonneg_right ((u.convex _ ht _ hx i).trans (q.range ht hx hy i).1) q.pos

theorem factors (hy : y ∈ Icc d (u.r t x)) (hz : z ∈ Icc d (u.r t x)) :
    slopeFactor y (u.g t x) ≤ C ∧
    |slopeFactor y (u.g t x) - slopeFactor z (u.g t x)| ≤ C * |y-z| := by
  have hs := q.spectral ht hx hy 0
  obtain ⟨U,hU,_⟩ := hs.1
  obtain ⟨v,hv,hn,_⟩ := hs.2 U hU
  exact (q.bound _ ht _ hx v ⟨⟨hn,(hU.2 _ hv).1⟩,(hU.2 _ hv).2⟩ _ hy _ hz).2.2.2

omit [NeZero n] in
theorem speed_diff (h : Speed F) (hy : y ∈ Icc d (u.r t x)) :
    DifferentiableWithinAt ℝ F (Ici 0) (u.mixedK t x y) := by
  rcases u.regular with hpos|hr
  · have hm : ∀ i, 0 < u.mixedK t x y i := fun i =>
      pos_of_mul_pos_right ((hpos _ ht _ hx i).trans_le (q.range ht hx hy i).1) q.pos.le
    have ho : IsOpen {v : Fin n → ℝ | ∀ i, 0 < v i} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact ((h.smooth.differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds hm)).differentiableWithinAt
  · exact hr.differentiableOn one_ne_zero _ (q.nonneg ht hx hy)

omit [NeZero n] in
theorem differentiable (h : Speed F) :
    DifferentiableOn ℝ (u.phi t x) (Icc d (u.r t x)) := by
  intro y hy
  have hf := h.spectral_derivative (k := u.mixedK t x) hy (fun _ hz => q.nonneg ht hx hz)
    (q.speed_diff ht hx h hy) (fun _ hz => q.variation ht hx hy hz)
    (u.power_sum ht hx q.lower hy)
  have hs : DifferentiableAt ℝ (fun z => slopeFactor z (u.g t x)) y := by
    have hh := sin_pos_of_pos_of_lt_pi (q.lower.trans_le hy.1)
      (hy.2.trans_lt (u.radius t ht x hx).2)
    have hg := u.g_nonneg _ ht _ hx
    unfold slopeFactor
    fun_prop (disch := positivity)
  exact hf.neg.fun_mul hs.differentiableWithinAt

end HeightControl
end Graph
end AncientSphere
