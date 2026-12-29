module

public import AncientSphere.TraceExtension
public import AncientSphere.TimeChange

/-!
# Principal directions at extrema of normal curvature

The material direction is an ordinary nonzero vector in a fixed chart.
At an extremum of the Rayleigh quotient it belongs to a principal
eigenspace. An orthogonal change within that eigenspace supplies the
first vector used in the proof of Theorem 4.1.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

abbrev D (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev V (n : ℕ) := ℝ × D n

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J L : D n →L[ℝ] E} {k : Fin n → ℝ} {w : D n}

def curvature (J L : D n →L[ℝ] E) (w : D n) := -⟪L w,J w⟫ / ‖J w‖^2

theorem curvature_smul {a : ℝ} (ha : a ≠ 0) :
    curvature J L (a • w) = curvature J L w := by
  rw [curvature,curvature,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_assoc,← sq,← mul_neg,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-- J and L are the derivatives of position and inward unit normal. -/
structure Frame (J L : D n →L[ℝ] E) (k : Fin n → ℝ) where
  u : Fin n → D n
  ortho : Orthonormal ℝ (J ∘ u)
  eigen : ∀ i, L (u i) = -k i • J (u i)

namespace Frame

variable (A : Frame J L k)

theorem unit (i : Fin n) : ‖J (A.u i)‖ = 1 := A.ortho.1 i

theorem nonzero (i : Fin n) : A.u i ≠ 0 := by
  intro h
  have he := A.unit i
  simp [h] at he

theorem value (i : Fin n) : curvature J L (A.u i) = k i := by
  simp [curvature,A.eigen,real_inner_smul_left,A.unit]

variable [NeZero n]

def basis : Module.Basis (Fin n) ℝ (D n) :=
  basisOfLinearIndependentOfCardEqFinrank
    (LinearIndependent.of_comp J.toLinearMap A.ortho.linearIndependent) (by simp [D])

@[simp] theorem basis_apply (i : Fin n) : A.basis i = A.u i := by simp [basis]

theorem expand (w : D n) : (∑ i, ⟪J w,J (A.u i)⟫ • A.u i) = w := by
  have he (i) : ⟪J w,J (A.u i)⟫ = A.basis.repr w i := by
    have hh := A.ortho.inner_right_fintype (A.basis.repr w) i
    have h := congrArg J (A.basis.sum_repr w)
    simp only [map_sum,map_smul,basis_apply] at h
    simp only [Function.comp_apply,h] at hh
    exact (real_inner_comm _ _).trans hh
  simp only [he]
  simpa only [basis_apply] using A.basis.sum_repr w

include A in
theorem injective : Function.Injective J := by
  intro u v h
  have he := A.expand u
  rw [h,A.expand] at he
  exact he.symm

include A in
theorem sum_sq (w : D n) : ∑ i, ⟪J w,J (A.u i)⟫^2 = ‖J w‖^2 := by
  have h := congrArg (fun z => ⟪J w,J z⟫) (A.expand w)
  simpa only [map_sum,map_smul,inner_sum,real_inner_smul_right,sq,
    real_inner_self_eq_norm_sq] using h

theorem numerator (w : D n) :
    -⟪L w,J w⟫ = ∑ i, k i * ⟪J w,J (A.u i)⟫^2 := by
  have hh := congrArg L (A.expand w)
  simp only [map_sum,map_smul,A.eigen] at hh
  rw [← hh,sum_inner,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_comm (J (A.u i))]
  ring

include A in
theorem bounds (hw : w ≠ 0) {a b : ℝ} (hk : ∀ i, k i ∈ Icc a b) :
    curvature J L w ∈ Icc a b := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (show J w ≠ 0 from fun h => hw (A.injective (h.trans (map_zero J).symm))))
  rw [curvature,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,A.numerator,← A.sum_sq,
    Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hk i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hk i).2 (sq_nonneg _)⟩

theorem extremal (hw : w ≠ 0) {σ : ℝ} (hs : σ ≠ 0)
    (hm : ∀ i, σ * curvature J L w ≤ σ * k i) (i : Fin n) (hi : ⟪J w,J (A.u i)⟫ ≠ 0) :
    curvature J L w = k i := by
  have hp : ‖J w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    exact fun h => hw (A.injective (h.trans (map_zero J).symm))
  let a := fun j => ⟪J w,J (A.u j)⟫^2
  have hh : ∑ j, (σ * curvature J L w) * a j = ∑ j, σ * k j * a j := by
    simp only [a,mul_assoc,← Finset.mul_sum,A.sum_sq,← A.numerator,curvature,
      div_mul_cancel₀ _ (pow_ne_zero 2 hp)]
  apply mul_left_cancel₀ hs
  refine (hm i).eq_or_lt.resolve_right fun hlt => ?_
  exact hh.not_lt (Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_right (hm j) (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero hi)⟩)

include A in
theorem extremal_eigen (hw : w ≠ 0) {σ : ℝ} (hs : σ ≠ 0)
    (hm : ∀ i, σ * curvature J L w ≤ σ * k i) :
    L w = -curvature J L w • J w := by
  have hl := congrArg L (A.expand w)
  have hj := congrArg J (A.expand w)
  conv_rhs => rw [← hj,map_sum,Finset.smul_sum]
  conv_lhs => rw [← hl,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,A.eigen]
  by_cases h : ⟪J w,J (A.u i)⟫ = 0
  · simp [h]
  rw [A.extremal hw hs hm i h,smul_comm]


include A in
/-- The selected direction is included in a principal frame, even when
the extremal curvature has multiplicity greater than one. -/
theorem adapt (hw : w ≠ 0) {σ : ℝ} (hs : σ ≠ 0)
    (hm : ∀ i, σ * curvature J L w ≤ σ * k i) :
    ∃ (B : Frame J L k) (j : Fin n) (c : ℝ), 0 < c ∧ B.u j = c • w := by
  have hp : 0 < ‖J w‖ := norm_pos_iff.mpr fun h => hw (A.injective (h.trans (map_zero J).symm))
  obtain ⟨j,hj⟩ : ∃ i, ⟪J w,J (A.u i)⟫ ≠ 0 := by
    by_contra! h
    have hh := A.expand w
    simp [h,hw.symm] at hh
  let c := ‖J w‖⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  have hv : ‖J (c • w)‖ = 1 := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg hc.le,inv_mul_cancel₀ hp.ne']
  let d := A.u j - c • w
  have hd : L d = -k j • J d := by
    unfold d
    rw [map_sub,map_sub,A.eigen,map_smul,map_smul,A.extremal_eigen hw hs hm,
      A.extremal hw hs hm j hj,smul_sub,smul_comm c]
  let R := (ℝ ∙ J d)ᗮ.reflection
  let a := fun i => ⟪J d,J (A.u i)⟫ / ‖J d‖^2
  let b := fun i => A.u i - (a i + a i) • d
  have hb (i) : J (b i) = R (J (A.u i)) := by
    unfold b R a
    rw [map_sub,map_smul,Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply,neg_sub,two_smul,add_smul]
    rfl
  have he : J ∘ b = R ∘ (J ∘ A.u) := funext hb
  have hbo : Orthonormal ℝ (J ∘ b) := he.symm ▸ A.ortho.comp_linearIsometryEquiv R
  have hbl (i) : L (b i) = -k i • J (b i) := by
    by_cases h : k i = k j
    · unfold b
      rw [map_sub,map_sub,map_smul,map_smul,A.eigen,hd,smul_sub,h,smul_comm (a i + a i)]
    have hij : j ≠ i := fun h' => h (by rw [h'])
    have hi : ⟪J w,J (A.u i)⟫ = 0 := by
      by_contra hi
      exact h ((A.extremal hw hs hm i hi).symm.trans (A.extremal hw hs hm _ hj))
    have hz : a i = 0 := by
      have hji : ⟪J (A.u j),J (A.u i)⟫ = 0 := A.ortho.2 hij
      simp [a,d,inner_sub_left,hji,real_inner_smul_left,hi]
    simpa [b,hz] using A.eigen i
  refine ⟨⟨b,hbo,hbl⟩,j,c,hc,?_⟩
  apply A.injective
  change J (b j) = _
  rw [hb]
  unfold R d
  rw [map_sub]
  exact Submodule.reflection_sub ((A.unit j).trans hv.symm)

end Frame
end AncientSphere.Bundle

