module

public import AncientSphere.Transport
public import AncientSphere.HeightSpectrum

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

omit [FiniteDimensional ℝ E] in
private theorem angular_jet {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    grad f x v = fderiv ℝ f x v ∧
    hess f x v = fderiv ℝ (fderiv ℝ f) x v v - fderiv ℝ f x x := by
  let V := fun s : ℝ => -sin s • x + cos s • v
  have hc (s : ℝ) : HasDerivAt (arc x v) (V s) s :=
    ((hasDerivAt_cos s).smul_const x).add ((hasDerivAt_sin s).smul_const v)
  have he : V 0 = v := by simp [V]
  have hv : HasDerivAt V (-x) 0 := by
    simpa [V] using (((hasDerivAt_sin (0:ℝ)).neg.smul_const x).fun_add
      ((hasDerivAt_cos (0:ℝ)).smul_const v))
  have ht : Tendsto (arc x v) (𝓝 0) (𝓝 x) := by
    simpa using (hc 0).continuousAt.tendsto
  have h₁ : deriv (along f x v) =ᶠ[𝓝 0] fun s => fderiv ℝ f (arc x v s) (V s) := by
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hc s)).deriv
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (arc x v 0) := by simpa
  constructor
  · simpa only [grad,arc_zero,he] using h₁.eq_of_nhds
  · rw [hess,h₁.deriv_eq]
    simpa only [Function.comp_def,he,arc_zero,map_neg,sub_eq_add_neg] using
      ((h₂.comp_hasDerivAt _ (hc 0)).clm_apply hv).deriv

/-- The polar chart gives a linear first derivative and a quadratic
second derivative on the round tangent space. -/
theorem Solution.spatial_jet (u : Solution F e a b) (ht : t ∈ Icc a b) (hx : x ∈ equator e) :
    ∃ (G : tangentPlane e x) (H : tangentPlane e x →L[ℝ] tangentPlane e x),
      ∀ v : tangentPlane e x, ‖v‖ = 1 →
        grad (u.r t) x v.val = ⟪G,v⟫ ∧ hess (u.r t) x v.val = ⟪H v,v⟫ := by
  obtain ⟨R,hR,hr⟩ := u.extension t ht x hx
  let f := fun y : E => R (t,y)
  have hf : ContDiffAt ℝ 2 f x :=
    hR.comp x (f := fun y : E => (t,y)) (by fun_prop)
  let T := tangentPlane e x
  let D := fderiv ℝ f x
  let L := fderiv ℝ (fderiv ℝ f) x
  let G := (InnerProductSpace.toDual ℝ T).symm (D.comp T.subtypeL)
  let J : T →L[ℝ] T := {
    toFun := fun v => (InnerProductSpace.toDual ℝ T).symm ((L v.val).comp T.subtypeL)
    map_add' := by intros; simp [ContinuousLinearMap.add_comp]
    map_smul' := by intros; simp [ContinuousLinearMap.smul_comp]
    cont := by fun_prop }
  refine ⟨G,J - D x • ContinuousLinearMap.id ℝ T,?_⟩
  intro v hv
  obtain ⟨he,hx'⟩ := mem_tangentPlane.mp v.property
  have hv' : direction e x v.val := ⟨⟨hv,he⟩,hx'⟩
  have hc : Tendsto (fun s => (t,arc x v.val s)) (𝓝 0) (𝓝 (t,x)) := by
    have hc' : Continuous (arc x v.val) := by unfold arc; fun_prop
    simpa using ((continuous_const (y := t)).prodMk hc').continuousAt (x := 0) |>.tendsto
  have heq : along (u.r t) x v.val =ᶠ[𝓝 0] along f x v.val :=
    (hc.eventually hr).mono fun s hs => hs (arc_mem hx hv' s)
  obtain ⟨hg,hh⟩ := angular_jet hf v.val
  change deriv (along (u.r t) x v.val) 0 = _ ∧ deriv (deriv (along (u.r t) x v.val)) 0 = _
  rw [heq.deriv_eq,heq.deriv.deriv_eq]
  constructor
  · exact hg.trans (InnerProductSpace.toDual_symm_apply (x := (v : T))
      (y := D.comp T.subtypeL)).symm
  · change hess f x v.val = ⟪J v - D x • (v : T),(v : T)⟫
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
    exact hh.trans (congrArg (fun r => r - D x)
      (InnerProductSpace.toDual_symm_apply (x := (v : T))
        (y := (L v.val).comp T.subtypeL)).symm)
end Graph
end AncientSphere
