module

public import AncientSphere.MixedForm

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph
open Real ContinuousLinearMap
variable {z : ℝ}

/-- The square root of the polar metric in (2.4). -/
def rootMetric (G : E) (z : ℝ) : E →L[ℝ] E :=
  sin z • (1 : E →L[ℝ] E) + (√(sin z ^ 2 + ‖G‖^2) + sin z)⁻¹ •
    ((innerSL ℝ G).smulRight G)

theorem rootMetric_norm (G v : E) (hz : 0 < sin z) :
    ‖rootMetric G z v‖ ^ 2 = sin z ^ 2 * ‖v‖ ^ 2 + ⟪G,v⟫ ^ 2 := by
  let c := √(sin z ^ 2 + ‖G‖^2)
  have hc : 0 < c := by unfold c; positivity
  have he : c^2 = sin z ^ 2 + ‖G‖^2 := sq_sqrt (by positivity)
  have hh : 2*sin z*(c+sin z)⁻¹ + (c+sin z)⁻¹^2*‖G‖^2 = 1 := by
    field_simp
    nlinarith
  change ‖sin z • v + (c+sin z)⁻¹ • (⟪G,v⟫ • G)‖ ^ 2 = _
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm G v, norm_smul,norm_smul,norm_smul]
  simp only [Real.norm_eq_abs,mul_pow, sq_abs]
  linear_combination ⟪G,v⟫^2 * hh

theorem rootMetric_unit [FiniteDimensional ℝ E] (G : E) (hz : 0 < sin z) :
    IsUnit (rootMetric G z) := by
  have hinj : Function.Injective (rootMetric G z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hh := rootMetric_norm G v hz
    rw [hv,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    exact (by positivity : 0 < sin z ^ 2 * ‖v‖ ^ 2 + ⟪G,v⟫ ^ 2).ne hh
  exact isUnit_iff_bijective.mpr ⟨hinj,LinearMap.surjective_of_injective
    (f := (rootMetric G z).toLinearMap) hinj⟩

theorem rootMetric_diff (G : E) (hz : 0 < sin z) :
    DifferentiableAt ℝ (rootMetric G) z := by
  have h₁ : sin z ^ 2 + ‖G‖^2 ≠ 0 := by positivity
  have h₂ : √(sin z ^ 2 + ‖G‖^2) + sin z ≠ 0 := by positivity
  unfold rootMetric
  fun_prop (disch := assumption)

variable [FiniteDimensional ℝ E]

def realAdjoint : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => adjoint A
    map_add' := by intros; simp
    map_smul' := by intros; simp }

def heightForm (G : E) (H : E →L[ℝ] E) (u g z : ℝ) : E →L[ℝ] E :=
  cot z • (sin u ^ 2 • (1 : E →L[ℝ] E) +
    (1+(sin u^2+g)/(sin z^2+g)) • ((innerSL ℝ G).smulRight G)) -
      (2:ℝ)⁻¹ • (H + adjoint H)

theorem heightForm_inner (G v w : E) (H : E →L[ℝ] E) (u g z : ℝ) :
    ⟪heightForm G H u g z v,w⟫ = cot z * (sin u ^ 2 * ⟪v,w⟫ +
      (1+(sin u^2+g)/(sin z^2+g)) * (⟪G,v⟫ * ⟪G,w⟫)) -
        (2:ℝ)⁻¹ * (⟪H v,w⟫ + ⟪v,H w⟫) := by
  change ⟪cot z • (sin u^2 • v + (1+(sin u^2+g)/(sin z^2+g)) • (⟪G,v⟫ • G)) -
    (2:ℝ)⁻¹ • (H v + adjoint H v),w⟫ = _
  rw [inner_sub_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,inner_add_left,
    adjoint_inner_left]

def heightOperator (G : E) (H : E →L[ℝ] E) (u g z : ℝ) : E →L[ℝ] E :=
  let S := Ring.inverse (rootMetric G z)
  (slopeFactor z g)⁻¹ • (realAdjoint S * heightForm G H u g z * S)

theorem heightOperator_inner (G v w : E) (H : E →L[ℝ] E) (u g z : ℝ) :
    ⟪heightOperator G H u g z v,w⟫ = (slopeFactor z g)⁻¹ *
      ⟪heightForm G H u g z (Ring.inverse (rootMetric G z) v),
        Ring.inverse (rootMetric G z) w⟫ := by
  let S := Ring.inverse (rootMetric G z)
  change ⟪(slopeFactor z g)⁻¹ • (adjoint S (heightForm G H u g z (S v))),w⟫ = _
  rw [real_inner_smul_left,adjoint_inner_left]

theorem heightOperator_symm (G : E) (H : E →L[ℝ] E) (u g z : ℝ) :
    (heightOperator G H u g z).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪heightOperator G H u g z v,w⟫ = ⟪v,heightOperator G H u g z w⟫
  rw [real_inner_comm _ v, heightOperator_inner,heightOperator_inner,
    heightForm_inner,heightForm_inner]
  let S := Ring.inverse (rootMetric G z)
  rw [real_inner_comm (S v) (S w),real_inner_comm (H (S v)),real_inner_comm (S v) (H (S w))]
  ring

theorem heightOperator_diff (G : E) (H : E →L[ℝ] E) (u : ℝ) {g : ℝ} (hg : 0 ≤ g)
    (hz : 0 < sin z) : DifferentiableAt ℝ (heightOperator G H u g) z := by
  have h₁ : sin z ^ 2 + g ≠ 0 := by positivity
  have h₂ : slopeFactor z g ≠ 0 := (zero_lt_one.trans_le (factor_one hz hg)).ne'
  have h₃ : sin z ≠ 0 := hz.ne'
  have hd : DifferentiableAt ℝ (fun w => slopeFactor w g) z := by
    unfold slopeFactor; fun_prop (disch := assumption)
  have hf : DifferentiableAt ℝ (heightForm G H u g) z := by
    unfold heightForm
    simp only [Real.cot_eq_cos_div_sin]
    fun_prop (disch := assumption)
  have hs := (rootMetric_diff G hz).inverse (rootMetric_unit G hz)
  exact (hd.inv h₂).smul ((((realAdjoint (E := E)).differentiableAt.comp z hs).fun_mul hf).fun_mul hs)

theorem heightOperator_rayleigh (G v : E) (H : E →L[ℝ] E) (u g : ℝ)
    (hz : 0 < sin z) (hv : ‖v‖ = 1) :
    let w := rootMetric G z v
    ⟪heightOperator G H u g z w,w⟫ / ‖w‖ ^ 2 =
      mixedH z u g ⟪G,v⟫ ⟪H v,v⟫ := by
  have hi : Ring.inverse (rootMetric G z) (rootMetric G z v) = v := by
    change (Ring.inverse (rootMetric G z) * rootMetric G z) v = v
    rw [Ring.inverse_mul_cancel _ (rootMetric_unit G hz)]
    rfl
  dsimp only
  rw [heightOperator_inner,hi,rootMetric_norm G v hz,heightForm_inner,
    real_inner_self_eq_norm_sq,hv,one_pow,mul_one,mul_one,real_inner_comm (H v) v,
    mixedH,mixedA,denom,← div_eq_inv_mul, ← div_mul_eq_div_div]
  ring

end Graph
end AncientSphere
