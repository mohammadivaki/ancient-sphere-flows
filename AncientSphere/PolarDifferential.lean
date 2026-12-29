module

public import AncientSphere.MeridianGraph
public import AncientSphere.Transport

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

namespace Graph
variable {r : ℝ} {m : E}

/-- Differential of the polar immersion. The normal condition determines
the derivative of the angle in each round direction. -/
def polarMap (e x m : E) (r : ℝ) (L : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E where
  toFun v := L ((-sin r * ⟪v,L.symm m⟫ / ⟪meridian e x r,L.symm m⟫) •
    meridian e x r + sin r • v)
  map_add' v w := by
    rw [inner_add_left,mul_add,add_div,add_smul,smul_add,← map_add]
    congr 1
    abel
  map_smul' c v := by
    rw [real_inner_smul_left, RingHom.id_apply,← map_smul]
    congr 1
    module

lemma polarMap_tangent (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hc : ⟪meridian e x r,L.symm m⟫ < 0)
    (v : E) (hve : ⟪v,e⟫ = 0) (hxv : ⟪x,v⟫ = 0) :
    ⟪polarMap e x m r L v,L (arc e x r)⟫ = 0 ∧ ⟪m,polarMap e x m r L v⟫ = 0 := by
  have ha : ⟪meridian e x r,arc e x r⟫ = 0 := by
    have hex := (real_inner_comm x e).trans hx.2
    rw [meridian,arc]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      inner_self_one he,inner_self_one hx.1,hx.2,hex]
    ring
  have hv : ⟪v,arc e x r⟫ = 0 := by
    rw [arc,inner_add_right,real_inner_smul_right,hve,real_inner_smul_right,real_inner_comm x v,hxv]
    ring
  simp only [polarMap,LinearMap.coe_mk,AddHom.coe_mk]
  constructor
  · rw [L.inner_map_map,inner_add_left,real_inner_smul_left,ha,real_inner_smul_left,hv]
    ring
  · rw [real_inner_comm _ m,L.inner_map_eq_flip,inner_add_left,real_inner_smul_left,
      div_mul_cancel₀ _ hc.ne,real_inner_smul_left]
    ring

lemma polarMap_injective (hr : r ∈ Ioo (0:ℝ) π)
    (v : E) (hve : ⟪v,e⟫ = 0) (hxv : ⟪x,v⟫ = 0) (hv : polarMap e x m r L v = 0) :
    v = 0 := by
  simp only [polarMap,LinearMap.coe_mk,AddHom.coe_mk,map_eq_zero_iff _ L.injective] at hv
  have hh := congrArg (fun w : E => ⟪w,v⟫) hv
  have h : ⟪meridian e x r,v⟫ = 0 := by
    rw [meridian,inner_add_left,real_inner_smul_left,real_inner_comm,hve,real_inner_smul_left,hxv]
    ring
  rw [inner_add_left,real_inner_smul_left,h,mul_zero,zero_add,real_inner_smul_left,
    inner_zero_left] at hh
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sin_pos_of_mem_Ioo hr).ne')

lemma rotated_curve (L : E ≃ₗᵢ[ℝ] E) {γ : ℝ → E}
    (hd : ∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ γ z)
    (h₂ : DifferentiableAt ℝ (deriv γ) 0) :
    (∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ (L ∘ γ) z) ∧
    deriv (L ∘ γ) 0 = L (deriv γ 0) ∧
    HasDerivAt (deriv (L ∘ γ)) (L (deriv (deriv γ) 0)) 0 := by
  let A := L.toContinuousLinearEquiv.toContinuousLinearMap
  have he : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt (L ∘ γ) (L (deriv γ z)) z :=
    hd.mono fun z hz => A.hasFDerivAt.comp_hasDerivAt z hz.hasDerivAt
  exact ⟨he.mono fun _ hz => hz.differentiableAt,he.self_of_nhds.deriv,
    (A.hasFDerivAt.comp_hasDerivAt 0 h₂.hasDerivAt).congr_of_eventuallyEq
      (he.mono fun _ hz => hz.deriv)⟩

end Graph
end AncientSphere

