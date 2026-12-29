module

public import AncientSphere.Material

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


open AncientSphere.Graph Real
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x : E} {L : E ≃ₗᵢ[ℝ] E} {a b t : ℝ}

set_option maxHeartbeats 650000 in
/-- The normal acceleration only depends on the velocity. Differentiate
the defining equation twice along a curve in the surface. -/
theorem acceleration_level {D : ℝ × E → ℝ} {γ : ℝ → E}
    (hd : ContDiffAt ℝ ∞ D (t,γ 0))
    (h₁ : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ γ s)
    (h₂ : DifferentiableAt ℝ (deriv γ) 0)
    (hz : ∀ᶠ s in 𝓝 (0:ℝ), D (t,γ s) = 0) :
    fderiv ℝ (fderiv ℝ D) (t,γ 0) (0,deriv γ 0) (0,deriv γ 0) +
      fderiv ℝ D (t,γ 0) (0,deriv (deriv γ) 0) = 0 := by
  let c := fun s => (t,γ s)
  let v := fun s => ((0:ℝ),deriv γ s)
  have hc : HasDerivAt c (v 0) 0 :=
    (hasDerivAt_const _ t).prodMk h₁.self_of_nhds.hasDerivAt
  have hv : HasDerivAt v ((0:ℝ),deriv (deriv γ) 0) 0 :=
    (hasDerivAt_const _ _).prodMk h₂.hasDerivAt
  have hD := ((hd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
  have he := (hD.hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply hv
  have hf : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ D (c s) :=
    hc.continuousAt.eventually (((hd.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ hh => hh.differentiableAt (by simp))
  have he' : HasDerivAt (fun s => fderiv ℝ D (c s) (v s)) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [h₁,hf,hz.eventually_nhds] with s hγ hds hz'
    have hc' : HasDerivAt c (v s) s := (hasDerivAt_const _ t).prodMk hγ.hasDerivAt
    exact (hds.hasFDerivAt.comp_hasDerivAt s hc').unique
      ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hz')
  exact he.unique he'

omit [TopologicalSpace X] in
theorem DefinedAt.normal_equal {i : X} (h : DefinedAt P N t i)
    (hu : ∀ j, ‖P t j‖ = 1) {γ η : ℝ → E}
    (hγ : γ 0 = P t i) (hη : η 0 = P t i)
    (hγ' : ∀ᶠ s in 𝓝 (0:ℝ), γ s ∈ range (P t) ∧ DifferentiableAt ℝ γ s)
    (hη' : ∀ᶠ s in 𝓝 (0:ℝ), η s ∈ range (P t) ∧ DifferentiableAt ℝ η s)
    (hγ'' : DifferentiableAt ℝ (deriv γ) 0) (hη'' : DifferentiableAt ℝ (deriv η) 0)
    (he : deriv γ 0 = deriv η 0) :
    ⟪deriv (deriv γ) 0,N t i⟫ = ⟪deriv (deriv η) 0,N t i⟫ := by
  obtain ⟨D,hD,hzero,hgrad⟩ := h
  have aux (c : ℝ → E) (hc : c 0 = P t i)
      (hd : ∀ᶠ s in 𝓝 (0:ℝ), c s ∈ range (P t) ∧ DifferentiableAt ℝ c s)
      (h₂ : DifferentiableAt ℝ (deriv c) 0) :
      fderiv ℝ (fderiv ℝ D) (t,P t i) (0,deriv c 0) (0,deriv c 0) +
        ⟪deriv (deriv c) 0,N t i⟫ = 0 := by
    have hh : Tendsto (fun s => (t,c s)) (𝓝 0) (𝓝 (t,P t i)) := by
      rw [← hc]
      exact tendsto_const_nhds.prodMk_nhds hd.self_of_nhds.2.continuousAt
    rw [← hgrad,← hc]
    apply acceleration_level (by rwa [hc]) (hd.mono fun _ h => h.2) h₂
    filter_upwards [hd,hh.eventually hzero] with s hs hz
    have hn : ‖c s‖ = 1 := by obtain ⟨j,hj⟩ := hs.1; rw [← hj,hu]
    exact (hz hn).mpr hs.1
  have h₁ := aux _ hγ hγ' hγ''
  rw [he] at h₁
  exact add_left_cancel (h₁.trans (aux _ hη hη' hη'').symm)

omit [TopologicalSpace X] in
theorem curve_second_form {i : X} {U : Fin n → E} {γ η ν V : ℝ → E} {v : E}
    {κ : Fin n → ℝ} (hd : DefinedAt P N t i)
    (hu : ∀ j, ‖P t j‖ = 1) (hm : ‖N t i‖ = 1) (ho : ⟪P t i,N t i⟫ = 0)
    (hb : M t = range fun j => (P t j,N t j))
    (hf : TangentFrame (P t i) (N t i) U)
    (hη : PrincipalCurve (M t) (P t i) (N t i) U κ v η ν V)
    (hγ : γ 0 = P t i) (hv : deriv γ 0 = v)
    (hγ' : ∀ᶠ s in 𝓝 (0:ℝ), γ s ∈ range (P t) ∧ DifferentiableAt ℝ γ s)
    (hγ'' : DifferentiableAt ℝ (deriv γ) 0) :
    ⟪deriv (deriv γ) 0,N t i⟫ = ∑ j, κ j * ⟪v,U j⟫ ^ 2 := by
  have he : deriv η =ᶠ[𝓝 0] V := hη.localCurve.mono fun _ he => he.2.1.deriv
  have hη' : ∀ᶠ s in 𝓝 (0:ℝ), η s ∈ range (P t) ∧ DifferentiableAt ℝ η s := by
    filter_upwards [hη.localCurve] with s hs
    have hh := hs.1
    rw [hb] at hh
    obtain ⟨j,hj⟩ := hh
    exact ⟨⟨j,congrArg Prod.fst hj⟩,hs.2.1.differentiableAt⟩
  have ha := (hη.acceleration hf (hu i) hm ho).congr_of_eventuallyEq he
  rw [hd.normal_equal hu hγ hη.point hγ' hη' hγ'' ha.differentiableAt
    (hv.trans hη.point_deriv.deriv.symm), ha.deriv,inner_add_left,
    real_inner_smul_left,ho,real_inner_smul_left,inner_self_one hm]
  ring

end AncientSphere

