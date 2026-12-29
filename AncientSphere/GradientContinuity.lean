module

public import AncientSphere.MeridianGraph

/-!
# Continuity of the squared norm of the spherical gradient

The meridian component of the inward normal is strictly negative. The
first variation of the support condition expresses the squared norm of
the gradient in terms of this component and the polar angle.
-/

@[expose] public section

noncomputable section

open Set Real
open scoped RealInnerProductSpace

namespace AncientSphere.MeridianGraph

open AncientSphere.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e : E} {L : E ≃ₗᵢ[ℝ] E}

theorem gc (f : Embedded F K M P N k)
    (c : MeridianGraph (Round.times (diag F)) M P e L) (he : ‖e‖ = 1)
    (hd : 3 ≤ Module.finrank ℝ E) :
    ContinuousOn (fun p : ℝ × E => ⨆ v : {v // direction e p.2 v}, (grad (c.r p.1) p.2 v.val)^2)
      (chartTimes (Round.times (diag F)) M (L e) ×ˢ equator e) := by
  let S := chartTimes (Round.times (diag F)) M (L e) ×ˢ equator e
  let m := fun p : ℝ × E => L.symm (N p.1 (c.label p.1 p.2))
  let a := fun p : ℝ × E => ⟪meridian e p.2 (c.r p.1 p.2),m p⟫
  have pair (t : ℝ) (ht : t ∈ Round.times (diag F)) (z : E) :
      (P t (c.label t z),N t (c.label t z)) ∈ M t := by
    rw [f.boundary _ ht]
    exact ⟨_,rfl⟩
  have ha (p : ℝ × E) (hp : p ∈ S) : a p < 0 := by
    obtain ⟨t,x⟩ := p
    obtain ⟨ht,hx⟩ := hp
    apply meridian_inward _ (ht.2 _ (pair t ht.1 x)) (c.angle _ ht _ hx)
    rw [c.graph _ ht _ hx]
    exact f.tangent _ ht.1 _
  have hr : ContinuousOn (fun p : ℝ × E => c.r p.1 p.2) S := c.rc f he
  have hN : ContinuousOn (fun p : ℝ × E => N p.1 (c.label p.1 p.2)) S :=
    f.normal.comp (continuousOn_fst.prodMk (c.label_continuous f he))
      (fun p hp => ⟨hp.1.1,mem_univ _⟩)
  have hc : ContinuousOn a S := by
    have hmer : ContinuousOn (fun p : ℝ × E => meridian e p.2 (c.r p.1 p.2)) S :=
      ((continuous_sin.comp_continuousOn hr).neg.smul continuousOn_const).add
        ((continuous_cos.comp_continuousOn hr).smul continuousOn_snd)
    have hm : ContinuousOn m S := L.symm.continuous.comp_continuousOn hN
    exact hmer.inner hm
  have hg : ContinuousOn (fun p : ℝ × E =>
      sin (c.r p.1 p.2)^2 * (1 - a p^2) / a p^2) S := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun p hp => pow_ne_zero 2 (ha p hp).ne
  apply hg.congr
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have hm : ‖m (t,x)‖ = 1 := by
    unfold m
    rw [L.symm.norm_map]
    exact f.unit t ht.1 _
  have hs : ∀ z ∈ equator e, 0 ≤ ⟪arc e z (c.r t z),m (t,x)⟫ := by
    intro z hz
    unfold m
    rw [← L.inner_map_eq_flip,c.graph _ ht _ hz]
    exact ((f.body _ ht.1).supports _ (pair _ ht.1 x)).2 _
      ((f.body _ ht.1).boundary _ (pair _ ht.1 z))
  have hz : ⟪arc e x (c.r t x),m (t,x)⟫ = 0 := by
    unfold m
    rw [← L.inner_map_eq_flip,c.graph _ ht _ hx]
    exact f.tangent t ht.1 _
  exact grad_sq_eq he hx hm hz (ha (t,x) ⟨ht,hx⟩) (exists_direction hd e x) rfl
    (fun v hv => spatial_contact hx hs hz hv (c.spatial f he ht hx v hv).1.self_of_nhds)

end AncientSphere.MeridianGraph
