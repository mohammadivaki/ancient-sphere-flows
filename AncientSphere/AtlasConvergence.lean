module

public import AncientSphere.Atlas
public import AncientSphere.Convergence

/-!
# Backward convergence in the fixed polar chart

Combine convexity, the bound for the mean curvature and the uniform estimates
of Lemma 5.2(2) to apply the compactness argument of Corollary 5.3.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x v m : E} {g : ℝ} {u : E → ℝ}

open AncientSphere.Graph

/-- At the contact point of a supporting hemisphere the normal acceleration
of the graph in each tangent direction is nonnegative. -/
theorem Graph.quotient_nonneg (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hv : direction e x v) (hr : u x ∈ Ioo (0 : ℝ) π) (hg : 0 ≤ g)
    (hm : ‖m‖ = 1) (hs : ∀ z ∈ equator e, 0 ≤ ⟪arc e z (u z),m⟫)
    (hz : ⟪arc e x (u x),m⟫ = 0) (hp : 0 < ⟪e,m⟫)
    (hgrad : g = ⨆ w : {w // direction e x w}, (grad u x w.val) ^ 2)
    (hd : ∀ w, direction e x w → (∀ᶠ z in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (along u x w) z) ∧ DifferentiableAt ℝ (deriv (along u x w)) 0) :
    0 ≤ normalCurvature u x g v := by
  let γ := polarCurve e u x v
  obtain ⟨h₁,h₂⟩ := polarCurve_regular e (hd v hv).1 (hd v hv).2
  rw [← polar_second_form he hx hv hr hg hm hs hz hp hgrad hd]
  apply div_nonneg _ (sq_nonneg _)
  have hl : IsLocalMin (fun s => ⟪γ s,m⟫) 0 := by
    apply Eventually.of_forall
    intro s
    change ⟪polarCurve e u x v 0,m⟫ ≤ ⟪polarCurve e u x v s,m⟫
    rw [polarCurve_zero,hz]
    exact hs _ (arc_mem hx hv s)
  apply second_variation_nonneg (g := fun s => ⟪deriv γ s,m⟫) hl
  · filter_upwards [h₁] with s hγ
    simpa [γ] using hγ.hasDerivAt.inner ℝ (hasDerivAt_const _ m)
  · simpa [γ] using h₂.hasDerivAt.inner ℝ (hasDerivAt_const _ m)

namespace PolarChart

variable [FiniteDimensional ℝ E] [NeZero n] {t₀ ε H : ℝ}


theorem corollary_5_3
    (c : PolarChart (Round.times (diag F)) M P N k e (LinearIsometryEquiv.refl ℝ E))
    (h : OuterGeometry F M P N k) (bd : Nested (Round.times (diag F)) K M)
    (hdim : Module.finrank ℝ E = n+2)
    (ht₀ : t₀ ∈ Round.times (diag F)) (he : ‖e‖ = 1)
    (hε : 0 < ε) (hp : ∀ m ∈ polar (K t₀), ε ≤ ⟪e,m⟫)
    (hH : ∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ y, ∑ i, k t y i ≤ H) :
    ∀ β ∈ Ioo (0:ℝ) 1, ConvergesC1Holder e
      (fun t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀} => c.r t.val)
      (fun x => ⨆ t : {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ t₀}, c.r t.val x) atBot β := by
  have hd : 3 ≤ Module.finrank ℝ E := by have := NeZero.pos n; omega
  have hchart : ∀ t ∈ Round.times (diag F), t ≤ t₀ →
      t ∈ chartTimes (Round.times (diag F)) M e := by
    intro t ht htt
    refine ⟨ht,?_⟩
    intro p h₁
    exact hε.trans_le (hp _ (polar_anti (bd.nested _ ht _ ht₀ htt)
      ((bd.body _ ht).supports _ h₁)))
  have hgraph : ∀ t ∈ Round.times (diag F), t ≤ t₀ → ∀ z ∈ equator e,
      ∃ m : E, (arc e z (c.r t z),m) ∈ M t ∧ ⟪arc e z (c.r t z),m⟫ = 0 := by
    intro t ht htt z hz
    have hc := hchart t ht htt
    have heq : arc e z (c.r t z) = P t (c.label t z) := c.graph t hc z hz
    rw [heq]
    exact ⟨_, c.pair_mem h.image hc z, h.orth _ ht _⟩
  apply bd.corollary_5_3 hd ht₀ he hε hp
    (fun t ht htt => c.angle t (hchart t ht htt)) hgraph
    (g := c.g) (fun t ht htt => c.grad_sq t (hchart t ht htt))
    (fun t ht htt => c.spatial t (hchart t ht htt)) (H := H)
  intro t ht htt z hz w hw
  have hc := hchart t ht htt
  obtain ⟨m,hm,hz'⟩ := hgraph t ht htt z hz
  have hp' := (bd.body _ ht).supports _ hm
  constructor
  · refine Graph.quotient_nonneg he hz hw (c.angle _ hc _ hz) (c.grad_nonneg hc hz)
      hp'.1 ?_ hz' (hc.2 _ hm) (c.grad_sq _ hc _ hz) (c.spatial _ hc _ hz)
    intro q hq
    exact hp'.2 _ (c.mem bd.body h.image hc hq)
  · have hs := c.curvatures h bd.body he hc hz
    exact (hs.upper hdim he hz hw (h.nonneg _ ht _)).trans (hH _ ht htt _)

end PolarChart

end AncientSphere

