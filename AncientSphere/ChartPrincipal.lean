module

public import AncientSphere.ChartDifferentials
public import AncientSphere.BundleNormal

/-!
# Principal coordinates and changes of material chart

The principal vectors at each point determine a linear change of
spatial parameters. Conversely, local inversion of the immersion
transfers these vectors to every overlapping material chart.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle.LocalChart

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {P N : ℝ → Y → E} {t : ℝ} {z : D n} {y : Y} {J : Set ℝ}

/-- Principal coordinates at one material point of a time slice. -/
def Indexed (X M : Y → E) (x : Y) (k : Fin n → ℝ) : Prop :=
  ∃ (ψ : (Fin n → ℝ) → Y) (U : Fin n → E),
    ContinuousAt ψ 0 ∧ ψ 0 = x ∧ TangentFrame (X x) (M x) U ∧
    ContDiffAt ℝ ∞ (X ∘ ψ) 0 ∧ ContDiffAt ℝ ∞ (M ∘ ψ) 0 ∧
    (∀ i, fderiv ℝ (X ∘ ψ) 0 (Pi.single i 1) = U i) ∧
    (∀ i, fderiv ℝ (M ∘ ψ) 0 (Pi.single i 1) = -k i • U i)

variable [FiniteDimensional ℝ E] (A : LocalChart J P N y n) (hJ : IsOpen J)
include A hJ

theorem indexed_exists (dim : Module.finrank ℝ E = n+2)
    (ht : t ∈ J) (hp : ∀ x, ‖P t x‖ = 1) (hm : ∀ x, ‖N t x‖ = 1)
    (ho : ∀ x, ⟪P t x,N t x⟫ = 0) :
    ∃ k : Fin n → ℝ, Monotone k ∧ Indexed (P t) (N t) y k := by
  obtain ⟨k,u,hk,hU,hu⟩ := A.frame_exists hJ dim ht A.zero hp hm ho
  let L : (Fin n → ℝ) →L[ℝ] D n :=
    ((Pi.basisFun ℝ (Fin n)).constr ℝ u).toContinuousLinearMap
  have hL (i : Fin n) : L (Pi.single i 1) = u i := by
    have hh := (Pi.basisFun ℝ (Fin n)).constr_basis ℝ u i
    rw [Pi.basisFun_apply] at hh
    exact hh
  let ψ := A.p ∘ L
  have he (Z : ℝ → Y → E) (hs : ContDiffAt ℝ ∞ (Z t ∘ A.p) 0) :
      ContDiffAt ℝ ∞ (Z t ∘ ψ) 0 ∧
      ∀ i, fderiv ℝ (Z t ∘ ψ) 0 (Pi.single i 1) = jacobian Z A.p t 0 (u i) := by
    have hg : ContDiffAt ℝ ∞ (Z t ∘ A.p) (L 0) := by rwa [map_zero]
    change ContDiffAt ℝ ∞ ((Z t ∘ A.p) ∘ L) 0 ∧
      ∀ i, fderiv ℝ ((Z t ∘ A.p) ∘ L) 0 (Pi.single i 1) = _
    refine ⟨hg.comp 0 L.contDiff.contDiffAt,fun i => ?_⟩
    rw [fderiv_comp _ (hg.differentiableAt (by simp)) L.differentiableAt,
      L.fderiv,ContinuousLinearMap.comp_apply,hL,map_zero]
    rfl
  obtain ⟨hP,dP⟩ := he P (A.sliceX hJ ht A.zero)
  obtain ⟨hN,dN⟩ := he N (A.sliceN hJ ht A.zero)
  have hc : ContinuousAt ψ 0 :=
    (A.p.continuousAt (by rw [map_zero]; exact A.zero)).comp L.continuous.continuousAt
  have hx : ψ 0 = y := by unfold ψ; rw [Function.comp_apply,map_zero,A.center]
  rw [A.center] at hU
  exact ⟨k,hk,ψ,_,hc,hx,hU,hP,hN,dP,fun i => (dN i).trans (hu i)⟩

theorem indexed_frame {k : Fin n → ℝ} (ht : t ∈ J) (hz : z ∈ A.p.source)
    (hp : ∀ x, ‖P t x‖ = 1) (h : Indexed (P t) (N t) (A.p z) k) :
    Nonempty (Frame (jacobian P A.p t z) (jacobian N A.p t z) k) := by
  let L := proj (jacobian P A.p t z)
  let g := L ∘ P t ∘ A.p
  have hs : Variation.Smooth g z := by
    filter_upwards [A.p.open_source.mem_nhds hz] with q hq
    exact L.contDiff.contDiffAt.comp q (A.sliceX hJ ht hq)
  have hd : fderiv ℝ g z = ContinuousLinearMap.id ℝ (D n) := by
    rw [show g = _ from rfl, fderiv_comp _ L.differentiableAt
      ((A.sliceX hJ ht hz).differentiableAt (by simp)),L.fderiv]
    exact ContinuousLinearMap.ext fun w => proj_left (A.regular _ ht _ hz) w
  have h0 : g z = 0 := by
    apply proj_zero
    exact fun w => (real_inner_comm _ _).trans
      (mem_tangentPlane.mp (A.position_tangent hJ ht hz hp w)).1
  obtain ⟨b,hb,hb0,_,hleft,_⟩ := inverse_local hs hd h0
  obtain ⟨ψ,U,hψ,hx,hU,hP,hN,dP,dN⟩ := h
  let ξ := b ∘ L ∘ P t ∘ ψ
  have he : (L ∘ P t ∘ ψ) 0 = 0 := by
    simp only [Function.comp_apply,hx]
    exact h0
  have hξ0 : ξ 0 = z := by unfold ξ; rw [Function.comp_apply,he,hb0]
  have hξ : ContDiffAt ℝ ∞ ξ 0 :=
    (show ContDiffAt ℝ ∞ b ((L ∘ P t ∘ ψ) 0) by rw [he]; exact hb.self_of_nhds).comp 0
      (L.contDiff.contDiffAt.comp 0 hP)
  have hh : A.p ∘ ξ =ᶠ[𝓝 0] ψ := by
    have hc : Tendsto ψ (𝓝 0) (𝓝 (A.p z)) := hx ▸ hψ.tendsto
    have hc' : Tendsto (A.p.symm ∘ ψ) (𝓝 0) (𝓝 z) := by
      simpa only [A.p.left_inv hz] using
        (A.p.symm.continuousAt (A.p.map_source hz)).tendsto.comp hc
    filter_upwards [hc.eventually (A.p.open_target.eventually_mem (A.p.map_source hz)),
      hc'.eventually hleft] with q hq hq'
    change b (L (P t (A.p (A.p.symm (ψ q))))) = A.p.symm (ψ q) at hq'
    rw [A.p.right_inv hq] at hq'
    exact (congrArg A.p hq').trans (A.p.right_inv hq)
  have heq (Z : ℝ → Y → E) (ha : ContDiffAt ℝ ∞ (Z t ∘ A.p) z) :
      fderiv ℝ (Z t ∘ ψ) 0 = (jacobian Z A.p t z).comp (fderiv ℝ ξ 0) := by
    have hd' : (Z t ∘ ψ) =ᶠ[𝓝 0] (Z t ∘ A.p) ∘ ξ :=
      hh.mono fun _ eq => congrArg (Z t) eq.symm
    rw [hd'.fderiv_eq,fderiv_comp _ ((hξ0.symm ▸ ha : ContDiffAt ℝ ∞ (Z t ∘ A.p) (ξ 0)).differentiableAt
      (by simp)) (hξ.differentiableAt (by simp)),hξ0]
    rfl
  let u := fun i : Fin n => fderiv ℝ ξ 0 (Pi.single i 1)
  have hu : jacobian P A.p t z ∘ u = U := by
    funext i
    rw [← dP,heq P (A.sliceX hJ ht hz)]
    rfl
  refine ⟨⟨u,hu.symm ▸ hU.ortho,?_⟩⟩
  intro i
  have hw := dN i
  rw [heq N (A.sliceN hJ ht hz),← hu] at hw
  exact hw

end AncientSphere.Bundle.LocalChart
