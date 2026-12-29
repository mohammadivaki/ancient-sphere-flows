module

public import AncientSphere.Backwards
public import AncientSphere.ReturnSphere
public import AncientSphere.ProjectedCurvature

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real

variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ} {e y : E} {H t₀ : ℝ}

/-- Polar graph representation of a time slice. -/
def Radial (M : Set (E × E)) (y : E) :=
  ∀ v ∈ equator y, ∃ p ∈ M, ∃ r ∈ Ioo (0:ℝ) π, p.1 = Graph.arc y v r

theorem Radial.project {D : Set (E × E)} (h : Radial D y) (hy : ‖y‖ = 1)
    (v : E) (hv : ‖v‖ = 1) (hvy : ⟪v,y⟫ = 0) :
    ∃ p ∈ D, ∃ s : ℝ, 0 < s ∧ Stereo.proj y p.1 = s • v := by
  obtain ⟨p,hp,r,hr,hp'⟩ := h v ⟨hv,hvy⟩
  have hc : 0 < 1 + cos r := by
    have := strictAntiOn_cos (show r ∈ Icc 0 π from ⟨hr.1.le,hr.2.le⟩)
      (show π ∈ Icc 0 π from ⟨pi_pos.le,le_rfl⟩) hr.2
    rw [cos_pi] at this
    linarith
  refine ⟨p,hp,(1+cos r)⁻¹ * sin r,mul_pos (inv_pos.mpr hc) (sin_pos_of_mem_Ioo hr),?_⟩
  rw [hp',Stereo.proj,Stereo.d,Graph.arc,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,hvy,inner_self_one hy,mul_zero,add_zero,mul_one]
  rw [show cos r • y + sin r • v + y = (1+cos r) • y + sin r • v by module,
    smul_add,smul_smul,inv_mul_cancel₀ hc.ne',one_smul,smul_smul]
  abel

/-- Lemma 5.2(1). The fixed ball about y supplies the same positive inradius
for every stereographic image. Apply Blaschke there and pull the balls back. -/
theorem Nested.lemma_5_2_i (h : Nested J K M) (ht : t₀ ∈ J)
    (hb : ∀ t ∈ J, t ≤ t₀ → NormalLift (M t) H)
    (hgraph : ∀ t ∈ J, ∀ y : E, ‖y‖ = 1 → HasPole (M t) y → Radial (M t) y) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ J, t ≤ t₀ → ∀ p ∈ M t,
      ∀ z : E, ‖z‖ = 1 → B ≤ ⟪z,B • p.1 + p.2⟫ → z ∈ K t ∧ (z ≠ p.1 → z ∈ interior (K t)) := by
  obtain ⟨y,hy,ε,hε,hi⟩ := (h.body _ ht).interior
  let A := max (2*H + 2) (max 1 (2 / (ε/2)))
  have ha : 2*H + 1 < A := lt_of_lt_of_le (by linarith : 2*H + 1 < 2*H + 2)
    (le_max_left _ _)
  have ha' : 1 ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have ha0 := zero_lt_one.trans_le ha'
  have haε : 2 ≤ A * (ε/2) := (div_le_iff₀ (by positivity : 0 < ε/2)).mp
    (le_trans (le_max_right _ _) (le_max_right _ _))
  let B := A / (ε^2/2)
  have hB : 0 < B := by unfold B; positivity
  have hAB : A ≤ B * (ε^2/2) := (div_le_iff₀ (by positivity : 0 < ε^2/2)).mp le_rfl
  refine ⟨B+1,by positivity,?_⟩
  intro t ht' hle p hp
  have bd := h.body t ht'
  have hl := hb _ ht' hle
  have hmargin (q : E × E) (hq : q ∈ M t) : ε ≤ ⟪y,q.2⟫ :=
    hi _ (polar_anti (h.nested _ ht' _ ht hle) (bd.supports _ hq))
  have hr := hgraph t ht' y hy (fun q hq => hε.trans_le (hmargin q hq))
  have hs := Stereo.projection hl bd hy hε hmargin
  have hball := hs.blaschke hy (half_pos hε) ha ha' haε (Stereo.lift y p) (mem_image_of_mem _ hp)
  have hh (z : E) (hz : ∀ n ∈ polar (K t), 0 ≤ ⟪z,n⟫) : z ∈ K t :=
    bd.closedHull _ (fun q hq => hz _ (bd.supports _ hq))
  apply single_contact hh (hl.point _ hp) (by linarith : B < B+1)
  exact Stereo.pullback_ball bd hl hy hε hmargin (hr.project hy) ha0 hB hAB p hp hball

variable [FiniteDimensional ℝ E]

/-- Theorem 5.4. The closed backward union inherits the interior sphere condition.
The smaller-cap alternative in Theorem 5.1 is excluded by spherical avoidance. -/
theorem Nested.theorem_5_4 (h : Nested J K M) (ht : t₀ ∈ J)
    (hb : ∀ t ∈ J, t ≤ t₀ → NormalLift (M t) H)
    (hgraph : ∀ t ∈ J, ∀ y : E, ‖y‖ = 1 → HasPole (M t) y → Radial (M t) y)
    (hboundary : ∀ e ∈ poles J K, ∀ x ∈ limitCone J K, ‖x‖ = 1 → ⟪x,e⟫ = 0 →
      x ∈ closure (Prod.fst '' pastLift J M t₀))
    (noCap : ∀ a : E, ∀ b : ℝ, 0 < b →
      ∃ t ∈ J, t ≤ t₀ ∧ ∃ p ∈ M t, ⟪p.1,a⟫ < b) :
    ∃ e ∈ poles J K, limitCone J K = {x : E | 0 ≤ ⟪x,e⟫} ∧ ∀ m ∈ poles J K, m = e := by
  obtain ⟨e,he⟩ := h.exists_pole
  obtain ⟨B,hB,hroll⟩ := h.lemma_5_2_i ht hb hgraph
  have hD : e ∈ polar (limitCone J K) := by rwa [h.limit_polar]
  have hball : ∀ x ∈ limitCone J K, ‖x‖ = 1 → ⟪x,e⟫ = 0 → InteriorSphere (limitCone J K) x := by
    intro x hx hn hxe
    refine ball_closed hB h.limit_hull ?_ (hboundary e he x hx hn hxe)
    rintro p ⟨t,ht',hle,hp⟩
    have hl := hb _ ht' hle
    exact ⟨hl.point _ hp,hl.normal _ hp,hl.orth _ hp,
      fun z hz hs => mem_limit ht' (hroll t ht' hle _ hp z hz hs).1⟩
  rcases theorem_5_1 isClosed_closure hD h.limit_hull hball with hd|⟨a,b,hb',hsmall⟩
  · refine ⟨e,he,hd,?_⟩
    intro m hm
    rw [← h.limit_polar] at hm
    have hh : e - m ∈ limitCone J K := by
      rw [limitCone,hd]
      change 0 ≤ ⟪e-m,e⟫
      rw [inner_sub_left,inner_self_one hD.1]
      exact sub_nonneg.mpr (le_one_inner hm.1 hD.1)
    have hpos := hm.2 _ hh
    rw [inner_sub_left,inner_self_one hm.1,real_inner_comm m e] at hpos
    have hnorm : ‖m-e‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real,hm.1,hD.1]
      linarith [le_one_inner hm.1 hD.1]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · obtain ⟨t,ht',hle,p,hp,hbad⟩ := noCap a b hb'
    exact (hbad.not_ge (hsmall _ (mem_limit ht' ((h.body _ ht').boundary _ hp))
      ((hb _ ht' hle).point _ hp))).elim

end AncientSphere

