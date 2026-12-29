module

public import AncientSphere.Atlas
public import AncientSphere.PolarExistence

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

/-- Local defining functions of the evolving boundary, normalized at the
base point by the inward unit normal. -/
def DefinedAt (P N : ℝ → X → E) (t : ℝ) (i : X) :=
  ∃ D : ℝ × E → ℝ, ContDiffAt ℝ ∞ D (t,P t i) ∧
    (∀ᶠ z in 𝓝 (t,P t i), ‖z.2‖ = 1 → (D z = 0 ↔ z.2 ∈ range (P z.1))) ∧
    ∀ v, fderiv ℝ D (t,P t i) (0,v) = ⟪v,N t i⟫

omit [TopologicalSpace X] in
theorem meridian_inward {i : X} (hc : ⟪L (arc e x a),N t i⟫ = 0)
    (hp : 0 < ⟪L e,N t i⟫) (ha : a ∈ Ioo (0:ℝ) π) :
    ⟪meridian e x a,L.symm (N t i)⟫ < 0 := by
  rw [L.inner_map_eq_flip] at hc hp
  rw [(pole_components hc).1] at hp
  exact neg_of_mul_pos_right hp (neg_nonpos.mpr (sin_pos_of_mem_Ioo ha).le)

private lemma invertible_line (g : ℝ →L[ℝ] ℝ) (hg : g 1 ≠ 0) : g.IsInvertible := by
  have he (z : ℝ) : g z = z * g 1 := by simpa using g.map_smul z 1
  have hi : Function.Injective g := fun x y h => mul_right_cancel₀ hg (by rwa [← he, ← he])
  have hs : Function.Surjective g := fun y => ⟨y / g 1, by rw [he, div_mul_cancel₀ y hg]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective g (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩

omit [TopologicalSpace X] in
/-- Local polar coordinates by the implicit function theorem. Transversality
follows from the strict support inequality at the pole. -/
theorem DefinedAt.local_angle [FiniteDimensional ℝ E] {i : X}
    (defn : DefinedAt P N t i) (hp : 0 < ⟪L e,N t i⟫)
    (htan : ⟪P t i,N t i⟫ = 0) (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (ha : a ∈ Ioo (0:ℝ) π) (hg : L (arc e x a) = P t i) :
    ∃ r : ℝ × E → ℝ, ContDiffAt ℝ ∞ r (t,x) ∧ r (t,x) = a ∧
      ∀ᶠ z in 𝓝 (t,x), z.2 ∈ equator e →
        r z ∈ Ioo (0:ℝ) π ∧ L (arc e z.2 (r z)) ∈ range (P z.1) := by
  obtain ⟨D,hD,hzero,hgrad⟩ := defn
  let G := fun z : (ℝ × E) × ℝ => (z.1.1,L (arc e z.1.2 z.2))
  have hg' : G ((t,x),a) = (t,P t i) := Prod.ext rfl hg
  have hc : ContDiff ℝ ∞ G := by unfold G arc; fun_prop
  have hf : ContDiffAt ℝ ∞ (D ∘ G) ((t,x),a) :=
    (show ContDiffAt ℝ ∞ D (G ((t,x),a)) by rwa [hg']).comp _ hc.contDiffAt
  have hh : ⟪L (meridian e x a),N t i⟫ < 0 := by
    rw [L.inner_map_eq_flip]
    exact meridian_inward (by rwa [hg]) hp ha
  have heq : D (t,P t i) = 0 :=
    (hzero.self_of_nhds (by rw [← hg,L.norm_map,StarAbout.unit_arc he hx])).mpr ⟨i,rfl⟩
  have hinv : ((fderiv ℝ (D ∘ G) ((t,x),a)) ∘L .inr ℝ (ℝ × E) ℝ).IsInvertible := by
    apply invertible_line
    have h := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq a
      ((hasDerivAt_const a (t,x)).prodMk (hasDerivAt_id' a)) rfl
    have h' := (hD.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq a
      ((hasDerivAt_const a t).prodMk (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a
        (arc_deriv e x a))) hg'.symm
    change fderiv ℝ (D ∘ G) ((t,x),a) (0,1) ≠ 0
    rw [h.unique h',hgrad]
    exact hh.ne
  let r := hf.implicitFunction (by simp) hinv
  have hr : ContDiffAt ℝ ∞ r (t,x) := hf.contDiffAt_implicitFunction _ _
  have hr' : r (t,x) = a := hf.implicitFunction_apply_self _ _
  refine ⟨r,hr,hr',?_⟩
  have htend : Tendsto (fun z => G (z,r z)) (𝓝 (t,x)) (𝓝 (t,P t i)) := by
    rw [← hg',← hr']
    exact (hc.continuous.continuousAt).tendsto.comp
      (continuousAt_id.prodMk_nhds hr.continuousAt)
  filter_upwards [hf.eventually_apply_implicitFunction (by simp) hinv,
    hr.continuousAt.eventually (isOpen_Ioo.eventually_mem (hr'.symm ▸ ha : r (t,x) ∈ Ioo (0:ℝ) π)),
    htend.eventually hzero] with z hz hz' hzc hx'
  refine ⟨hz', (hzc (by simp only [G,L.norm_map,StarAbout.unit_arc he hx'])).mp ?_⟩
  exact hz.trans (by rw [Function.comp_apply,hg',heq])

end AncientSphere

