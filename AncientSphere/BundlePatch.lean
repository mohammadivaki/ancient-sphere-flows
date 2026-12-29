module

public import AncientSphere.BundleFrame
public import AncientSphere.Coordinates
public import AncientSphere.SphericalSolution

/-!
# Smooth material coordinates and changes of frame

A fixed chart in the material parameters is used on the whole ancient
interval. The principal coordinates at an individual point are supplied
by the classical solution. We transfer their derivatives using a local
inverse of the immersion.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}

def pull (p : D n → Y) (P : ℝ → Y → E) (u : V n) := P u.1 (p u.2)
def slice (P : ℝ → Y → E) (p : D n → Y) (t : ℝ) := P t ∘ p

/-- Smooth local coordinates on the embedded material hypersurface.
The last condition is a local coordinate projection on the image. -/
structure Patch (P N : ℝ → Y → E) (y : Y) (n : ℕ) where
  p : D n → Y
  center : p 0 = y
  covers : p '' Metric.ball 0 (1/2) ∈ 𝓝 y
  continuous : ContinuousOn p (Metric.ball 0 2)
  position : ContDiffOn ℝ ∞ (pull p P) (Iio 0 ×ˢ Metric.ball 0 2)
  normal : ContDiffOn ℝ ∞ (pull p N) (Iio 0 ×ˢ Metric.ball 0 2)
  projection : ∀ t < 0, ∀ z ∈ Metric.ball 0 2,
    ∃ B : E → D n, ContDiffAt ℝ ∞ B (P t (p z)) ∧ B (P t (p z)) = z ∧
      ∀ᶠ q in 𝓝 (P t (p z)), q ∈ range (P t) → P t (p (B q)) = q

/-- Smooth classical solution on the ancient interval. -/
structure Family (F : (Fin n → ℝ) → ℝ) (K : ℝ → Set E) (P N : ℝ → Y → E)
    (k : ℝ → Y → Fin n → ℝ) : Prop extends ClassicalSolution F K P N k where
  patches : ∀ y, Nonempty (Patch P N y n)

theorem ball_large (hz : z ∈ Metric.closedBall (0:D n) 1) : z ∈ Metric.ball 0 2 :=
  Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by norm_num))

def spatial (u : D n) : V n := (0,u)
def time (n : ℕ) : V n := (1,0)

def jacobian (P : ℝ → Y → E) (p : D n → Y) (t : ℝ) (z : D n) :=
  fderiv ℝ (P t ∘ p) z

variable {p : D n → Y}

omit [TopologicalSpace Y] in
theorem jacobian_eq (h : DifferentiableAt ℝ (pull p P) (t,z)) (w : D n) :
    jacobian P p t z w = Variation.D (spatial w) (pull p P) (t,z) := by
  have he : P t ∘ p = pull p P ∘ fun q => (t,q) := rfl
  have hd : HasFDerivAt (fun q : D n => (t,q)) (ContinuousLinearMap.inr ℝ ℝ (D n)) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id _)
  rw [jacobian,he,fderiv_comp _ h hd.differentiableAt,hd.fderiv]
  rfl

namespace Patch

variable (A : Patch P N y n)

theorem smoothX (ht : t < 0) (hz : z ∈ Metric.ball 0 2) :
    Variation.Smooth (pull A.p P) (t,z) := by
  have ho : IsOpen (Iio (0:ℝ) ×ˢ Metric.ball (0:D n) 2) := isOpen_Iio.prod Metric.isOpen_ball
  filter_upwards [ho.mem_nhds (show (t,z) ∈ _ from ⟨ht,hz⟩)] with q hq
  exact A.position.contDiffAt (ho.mem_nhds hq)

theorem smoothN (ht : t < 0) (hz : z ∈ Metric.ball 0 2) :
    Variation.Smooth (pull A.p N) (t,z) := by
  have ho : IsOpen (Iio (0:ℝ) ×ˢ Metric.ball (0:D n) 2) := isOpen_Iio.prod Metric.isOpen_ball
  filter_upwards [ho.mem_nhds (show (t,z) ∈ _ from ⟨ht,hz⟩)] with q hq
  exact A.normal.contDiffAt (ho.mem_nhds hq)

theorem sliceX (ht : t < 0) (hz : z ∈ Metric.ball 0 2) : ContDiffAt ℝ ∞ (P t ∘ A.p) z :=
  (A.smoothX ht hz).self_of_nhds.comp (f := fun q => (t,q)) z (by fun_prop)

theorem sliceN (ht : t < 0) (hz : z ∈ Metric.ball 0 2) : ContDiffAt ℝ ∞ (N t ∘ A.p) z :=
  (A.smoothN ht hz).self_of_nhds.comp (f := fun q => (t,q)) z (by fun_prop)

variable (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0)
include f hJ

/-- Principal vectors in the fixed chart. -/
theorem principal (ht : t < 0) (hz : z ∈ Metric.ball 0 2) :
    ∃ a : Frame (jacobian P A.p t z) (jacobian N A.p t z) (k t (A.p z)),
      TangentFrame (P t (A.p z)) (N t (A.p z)) (jacobian P A.p t z ∘ a.u) := by
  have ht' : t ∈ Round.times (diag F) := by rwa [hJ]
  obtain ⟨ψ,U,hx,hU,hP,hN,hp,hn⟩ := f.charts _ ht' (A.p z)
  obtain ⟨B,hB,hb,hb'⟩ := A.projection _ ht z hz
  have he : (P t ∘ ψ) 0 = P t (A.p z) := by rw [Function.comp_apply,hx]
  let g := B ∘ P t ∘ ψ
  have hg : ContDiffAt ℝ ∞ g 0 := (he.symm ▸ hB).comp 0 hP
  have hg0 : g 0 = z := by unfold g; rw [Function.comp_apply,he,hb]
  have hψ : A.p ∘ g =ᶠ[𝓝 0] ψ := by
    have hc : Tendsto (P t ∘ ψ) (𝓝 0) (𝓝 (P t (A.p z))) := he ▸ hP.continuousAt.tendsto
    filter_upwards [hc.eventually hb'] with q hq
    exact f.injective _ ht' (hq ⟨ψ q,rfl⟩)
  have heq (Z : ℝ → Y → E) (hs : ContDiffAt ℝ ∞ (Z t ∘ A.p) z) :
      fderiv ℝ (Z t ∘ ψ) 0 = (jacobian Z A.p t z).comp (fderiv ℝ g 0) := by
    have hd : (Z t ∘ ψ) =ᶠ[𝓝 0] (Z t ∘ A.p) ∘ g :=
      hψ.mono fun _ h => congrArg (Z t) h.symm
    rw [hd.fderiv_eq,fderiv_comp _ ((hg0.symm ▸ hs : ContDiffAt ℝ ∞ (Z t ∘ A.p) (g 0)).differentiableAt
      (by simp)) (hg.differentiableAt (by simp)),hg0]
    rfl
  let u := fun i : Fin n => fderiv ℝ g 0 (Pi.single i 1)
  have hu : jacobian P A.p t z ∘ u = U := by
    funext i
    rw [← hp,heq P (A.sliceX ht hz)]
    rfl
  have hU' : TangentFrame (P t (A.p z)) (N t (A.p z)) (jacobian P A.p t z ∘ u) := by
    rw [hu]
    exact hU
  refine ⟨⟨u,hU'.ortho,?_⟩,hU'⟩
  intro i
  have hh := hn i
  rw [heq N (A.sliceN ht hz),← hu] at hh
  exact hh

end Patch

namespace Family

variable (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0)
include f hJ

theorem boundary (ht : t < 0) : ClosedBoundary (P t) (N t) := by
  have ht' : t ∈ Round.times (diag F) := by rwa [hJ]
  refine ⟨f.normal.comp_continuous (f := fun y => (t,y)) (by fun_prop) (fun _ => ⟨ht',mem_univ _⟩),
    f.sphere t ht',f.unit t ht',f.tangent t ht',?_⟩
  rintro q hq h ⟨u,hu⟩
  have b := f.body _ ht'
  have hmem : q ∈ K t := b.closedHull q (by rintro _ ⟨x,rfl⟩; exact h x)
  obtain ⟨_,⟨x,rfl⟩,he⟩ := f.covers t ht' _ hmem hq ⟨_,b.supports _ ⟨u,rfl⟩,hu⟩
  exact ⟨x,he⟩

end Family
end AncientSphere.Bundle

