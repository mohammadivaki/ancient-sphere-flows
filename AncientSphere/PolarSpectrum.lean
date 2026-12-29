module

public import AncientSphere.PolarDifferential
public import AncientSphere.PrincipalSpectrum
public import AncientSphere.Acceleration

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

variable [FiniteDimensional ℝ E] [CompactSpace X]
variable (f : Embedded F K M P N k)
variable (c : MeridianGraph (Round.times (diag F)) M P e L) (he : ‖e‖ = 1)
include f he

/-- Identify the variational spectrum of the polar immersion with its
principal curvatures in the original orthonormal frame. -/
theorem MeridianGraph.principal (ht : t ∈ chartTimes (Round.times (diag F)) M (L e))
    (hx : x ∈ equator e) :
    spectrum e x (normalAcceleration e (c.r t) x (L.symm (N t (c.label t x))))
      (k t (c.label t x)) := by
  let i := c.label t x
  let m := N t i
  let r := c.r t x
  let A := polarMap e x m r L
  have hm : (P t i,m) ∈ M t := by rw [f.boundary _ ht.1]; exact ⟨i,rfl⟩
  have hn := f.unit _ ht.1 i
  have htng := f.tangent _ ht.1 i
  have hr := c.angle _ ht _ hx
  have hgr : L (arc e x r) = P t i := c.graph _ ht _ hx
  have hcm : ⟪meridian e x r,L.symm m⟫ < 0 :=
    meridian_inward (by rw [hgr]; exact htng) (ht.2 _ hm) hr
  have hin (v : E) (hv : ⟪v,e⟫ = 0) (hv' : ⟪x,v⟫ = 0) :
      ⟪A v,P t i⟫ = 0 ∧ ⟪m,A v⟫ = 0 := by
    rw [← hgr]
    exact polarMap_tangent he hx hcm v hv hv'
  have hinj : ∀ v, ⟪v,e⟫ = 0 → ⟪x,v⟫ = 0 → A v = 0 → v = 0 :=
    polarMap_injective hr
  obtain ⟨U,hU,hcurve⟩ := f.shape _ ht.1 i
  have hsurj := tangent_surjective A he hx (f.sphere _ ht.1 i)
    ⟨hn,(real_inner_comm _ _).trans htng⟩ hin hinj
  refine spectrum_transport A hin hinj hsurj ?_ (principalQuotient_smul U (k t i))
    (hU.spectrum (f.ordered _ ht.1 i))
  intro v hv
  obtain ⟨h₁,h₂⟩ := c.spatial f he ht hx v hv
  let γ := polarCurve e (c.r t) x v
  obtain ⟨hγ,hγ',hγ''⟩ := rotated_curve L (polarCurve_regular e h₁ h₂).1
    (polarCurve_regular e h₁ h₂).2
  have hs (z : E) (hz : z ∈ equator e) :
      0 ≤ ⟪arc e z (c.r t z),L.symm m⟫ := by
    rw [← L.inner_map_eq_flip,c.graph _ ht _ hz]
    have hj : (P t (c.label t z),N t (c.label t z)) ∈ M t := by
      rw [f.boundary _ ht.1]
      exact ⟨_,rfl⟩
    exact ((f.body _ ht.1).supports _ hm).2 _ ((f.body _ ht.1).boundary _ hj)
  have hc := spatial_contact hx hs
    (by rw [← L.inner_map_eq_flip,c.graph _ ht _ hx]; exact htng) hv h₁.self_of_nhds
  have hvel : deriv (L ∘ γ) 0 = A v := by
    rw [show deriv (L ∘ γ) 0 = L (deriv γ 0) from hγ']
    unfold γ
    rw [polarCurve_velocity e h₁.self_of_nhds]
    have heq : grad (c.r t) x v = -sin r * ⟪v,L.symm m⟫ / ⟪meridian e x r,L.symm m⟫ := by
      apply (eq_div_iff hcm.ne).mpr
      unfold r
      linarith only [hc]
    rw [heq]
    rfl
  have htang := hin _ hv.1.2 hv.2
  obtain ⟨η,ν,V,hη⟩ := hcurve _ ((real_inner_comm _ _).trans htang.1) htang.2
  have hab : (L ∘ γ) 0 = P t i := by
    simpa only [Function.comp_apply,γ,polarCurve,along,arc_zero] using hgr
  have mem : ∀ᶠ s in 𝓝 (0:ℝ), (L ∘ γ) s ∈ range (P t) ∧ DifferentiableAt ℝ (L ∘ γ) s :=
    hγ.mono fun s hs' => ⟨⟨_,(c.graph _ ht _ (arc_mem hx hv s)).symm⟩,hs'⟩
  have hh := curve_second_form (f.defining _ ht.1 i) (f.sphere _ ht.1)
    hn htng (f.boundary _ ht.1) hU hη hab hvel mem hγ''.differentiableAt
  have hvA : A v = L (deriv γ 0) := hvel.symm.trans hγ'
  unfold principalQuotient
  rw [← hh,hγ''.deriv,L.inner_map_eq_flip,hvA,L.norm_map]
  rfl

end AncientSphere

