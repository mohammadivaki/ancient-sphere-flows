module

public import AncientSphere.Shape

/-!
# Curves in principal coordinates

At a fixed time we prescribe the first two derivatives of a curve in
the parameter space. The velocity gives the desired tangent vector.
The second derivative cancels the tangential component of the ambient
acceleration at the base point. Thus the covariant acceleration vanishes
there, which is the geodesic identity used in the curvature computation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type*} {n : ℕ}

/-- A local parametrization in principal directions at each material point.
The immersion and the normal are smooth in these coordinates. -/
def PrincipalCoordinates (J : Set ℝ) (P N : ℝ → X → E) (k : ℝ → X → Fin n → ℝ) : Prop :=
  ∀ t ∈ J, ∀ x, ∃ (ψ : (Fin n → ℝ) → X) (U : Fin n → E),
    ψ 0 = x ∧ TangentFrame (P t x) (N t x) U ∧
    ContDiffAt ℝ ∞ (P t ∘ ψ) 0 ∧ ContDiffAt ℝ ∞ (N t ∘ ψ) 0 ∧
    (∀ i, fderiv ℝ (P t ∘ ψ) 0 (Pi.single i 1) = U i) ∧
    (∀ i, fderiv ℝ (N t ∘ ψ) 0 (Pi.single i 1) = -k t x i • U i)

namespace PrincipalCoordinates

private lemma on_basis (A : (Fin n → ℝ) →L[ℝ] E) (a : Fin n → ℝ) :
    A a = ∑ i, a i • A (Pi.single i 1) := by
  have ha := (Pi.basisFun ℝ (Fin n)).sum_repr a
  simpa only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply] using
    (congrArg A ha).symm

private lemma chart_velocity {U : Fin n → E} {A : (Fin n → ℝ) →L[ℝ] E}
    (hA : ∀ i, A (Pi.single i 1) = U i) (a : Fin n → ℝ) :
    A a = ∑ i, a i • U i := by
  rw [on_basis]
  simp only [hA]

private lemma chart_normal {U : Fin n → E} {A : (Fin n → ℝ) →L[ℝ] E}
    {k : Fin n → ℝ} (hA : ∀ i, A (Pi.single i 1) = -k i • U i)
    (hu : Orthonormal ℝ U) (a : Fin n → ℝ) (i : Fin n) :
    ⟪A a,U i⟫ = -k i * a i := by
  rw [on_basis, real_inner_comm]
  simp only [hA,smul_smul]
  exact (hu.inner_right_fintype (fun j => a j * -k j) i).trans (mul_comm _ _)

private def path (a b : Fin n → ℝ) (s : ℝ) :=
  s • a + (s^2/2) • b

@[simp] private lemma path_zero (a b : Fin n → ℝ) : path a b 0 = 0 := by
  simp [path]

private lemma path_deriv (a b : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (path a b) (a + s • b) s := by
  have h : HasDerivAt (fun z : ℝ => z^2/2) s s := by
    exact (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by ring)
  unfold path
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const a).fun_add (h.smul_const b)

private lemma path_deriv_zero (a b : Fin n → ℝ) :
    HasDerivAt (path a b) a 0 := by
  simpa using path_deriv a b 0

private lemma along_path {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : (Fin n → ℝ) → G} (hY : DifferentiableAt ℝ Y 0) (a b : Fin n → ℝ) :
    HasDerivAt (Y ∘ path a b) (fderiv ℝ Y 0 a) 0 := by
  have h : HasFDerivAt Y (fderiv ℝ Y 0) (path a b 0) := by
    rw [path_zero]
    exact hY.hasFDerivAt
  exact h.comp_hasDerivAt _ (path_deriv_zero a b)

private lemma acceleration {Y : (Fin n → ℝ) → E} (hY : ContDiffAt ℝ ∞ Y 0)
    (a b : Fin n → ℝ) :
    HasDerivAt (fun s => fderiv ℝ Y (path a b s) (a + s • b))
      (fderiv ℝ (fderiv ℝ Y) 0 a a + fderiv ℝ Y 0 b) 0 := by
  have h := (hY.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h' : HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  simpa [Function.comp_def] using (along_path h a b).clm_apply h'

private lemma curve_tangent {Y Z : ℝ → E} {s : ℝ} {w : E}
    (hY : HasDerivAt Y w s) (hu : ∀ r, ‖Y r‖ = 1)
    (hs : ∀ r, 0 ≤ ⟪Y r,Z s⟫) (ho : ⟪Y s,Z s⟫ = 0) :
    ⟪Y s,w⟫ = 0 ∧ ⟪Z s,w⟫ = 0 := by
  constructor
  · have h : HasDerivAt (fun r => ⟪Y r,Y r⟫) 0 s := by
      apply (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
      exact Eventually.of_forall fun r => inner_self_one (hu r)
    have hh := (hY.inner ℝ hY).unique h
    rw [real_inner_comm (Y s)] at hh
    linarith
  · have h : IsLocalMin (fun r => ⟪Y r,Z s⟫) s :=
      Eventually.of_forall fun r => ho.trans_le (hs r)
    have hh := h.hasDerivAt_eq_zero (hY.inner ℝ (hasDerivAt_const s (Z s)))
    rw [inner_zero_right,zero_add] at hh
    exact (real_inner_comm _ _).trans hh

variable {J : Set ℝ} {M : ℝ → Set (E × E)}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ}

/-- The principal coordinates yield the curves needed to compute the
normal curvature in every tangent direction. -/
theorem tangents (c : PrincipalCoordinates J P N k)
    (hm : ∀ t ∈ J, M t = range (fun z => (P t z,N t z)))
    (hu : ∀ t ∈ J, ∀ z, ‖P t z‖ = 1)
    (hs : ∀ t ∈ J, ∀ z y, 0 ≤ ⟪P t z,N t y⟫)
    (ho : ∀ t ∈ J, ∀ z, ⟪P t z,N t z⟫ = 0) : TangentMap J M P N k := by
  intro t ht x
  obtain ⟨ψ,U,hx,hU,hP,hN,hp,hn⟩ := c t ht x
  refine ⟨U,hU,?_⟩
  intro v hv₁ hv₂
  let Y := P t ∘ ψ
  let Z := N t ∘ ψ
  let a := fun i => ⟪v,U i⟫
  let B := fderiv ℝ (fderiv ℝ Y) 0 a a
  let b := fun i => -⟪B,U i⟫
  let γ := Y ∘ path a b
  let ν := Z ∘ path a b
  let V := fun s : ℝ => fderiv ℝ Y (path a b s) (a + s • b)
  have hV : HasDerivAt V (B + fderiv ℝ Y 0 b) 0 := acceleration hP a b
  have hν : HasDerivAt ν (fderiv ℝ Z 0 a) 0 :=
    along_path (hN.differentiableAt (by simp)) a b
  refine ⟨γ,ν,V,?_,?_,?_,?_,hν.differentiableAt,hV.differentiableAt,?_,?_⟩
  · simp [γ,Y,hx]
  · simp [ν,Z,hx]
  · rw [show V 0 = fderiv ℝ (P t ∘ ψ) 0 a by simp [V,Y],chart_velocity hp]
    exact (hU.expand v hv₁ hv₂).symm
  · have H : ∀ᶠ z in 𝓝 (0 : Fin n → ℝ), DifferentiableAt ℝ Y z :=
      ((hP.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hz =>
        hz.differentiableAt (by simp)
    have hpath : Tendsto (path a b) (𝓝 0) (𝓝 0) := by
      simpa only [path_zero] using (path_deriv_zero a b).continuousAt.tendsto
    filter_upwards [hpath.eventually H] with s h
    have hγ : HasDerivAt γ (V s) s := h.hasFDerivAt.comp_hasDerivAt s (path_deriv a b s)
    refine ⟨?_,hγ,curve_tangent (Z := ν) hγ (fun r => hu t ht _)
      (fun r => hs t ht _ _) (ho t ht _)⟩
    rw [hm t ht]
    exact ⟨ψ (path a b s),rfl⟩
  · intro i
    rw [hV.deriv,inner_add_left,chart_velocity hp,real_inner_comm (U i) (∑ j, b j • U j),
      hU.ortho.inner_right_fintype]
    exact add_neg_cancel _
  · intro i
    rw [hν.deriv]
    exact chart_normal hn hU.ortho a i

end PrincipalCoordinates
end AncientSphere
