module

public import AncientSphere.Rigidity
public import AncientSphere.Tilt

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {D : Set E} {x m n : E} {A : ℝ}

/-- The supporting-hemisphere formulation of a contained spherical ball.
A is the cotangent of its radius. -/
theorem ball_polar (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hxm : ⟪x,m⟫ = 0)
    (hA : 0 < A) (hball : ∀ z : E, ‖z‖ = 1 → A ≤ ⟪z,A • x + m⟫ → z ∈ D)
    (hn : n ∈ polar D) : 1 ≤ ⟪A • x + m,n⟫ := by
  let c := A • x + m
  let w := c - n
  let d := 1 - ⟪c,n⟫
  by_contra! hbad
  have hd : 0 < d := sub_pos.mpr hbad
  have hc : ‖c‖ ^ 2 = A^2 + 1 := by
    rw [show c = A • x + m from rfl,norm_add_sq_real,norm_smul,hx,hm,
      real_inner_smul_left,hxm,Real.norm_eq_abs,abs_of_pos hA]
    ring
  have hcn : ⟪c,n⟫ = 1 - d := by
    unfold d
    ring
  have hw : ‖w‖ ^ 2 = A^2 + 2*d := by
    unfold w
    rw [norm_sub_sq_real,hc,hn.1,hcn]
    ring
  have hp : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hcw : ⟪w,c⟫ = A^2 + d := by
    unfold w
    rw [inner_sub_left,real_inner_comm c n,hcn,real_inner_self_eq_norm_sq,hc]
    ring
  have hz : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hl : A ≤ ⟪‖w‖⁻¹ • w,c⟫ := by
    rw [real_inner_smul_left,hcw,inv_mul_eq_div,le_div_iff₀ hp]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow,hw]
    nlinarith [sq_nonneg d]
  have hu := hn.2 _ (hball _ hz hl)
  rw [real_inner_smul_left,show w = c - n from rfl,inner_sub_left,hcn,
    inner_self_one hn.1] at hu

  have hd' := nonneg_of_mul_nonneg_right hu (inv_pos.mpr hp)
  linarith

theorem polar_ball (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hxm : ⟪x,m⟫ = 0)
    (hA : 0 < A) (hc : ∀ n ∈ polar D, 1 ≤ ⟪A • x + m,n⟫)
    (hull : ∀ z : E, (∀ n ∈ polar D, 0 ≤ ⟪z,n⟫) → z ∈ D) :
    InteriorSphere D x := by
  refine ⟨m,A+1,hm,hxm,by positivity,single_contact hull hx (by linarith : A < A+1) ?_⟩
  intro z hz hball
  apply hull
  intro n hn
  have hnorm : ‖A • x + m - A • z‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,hxm,real_inner_smul_right,
      real_inner_comm z (A • x + m),norm_smul,norm_smul,hx,hz,hm,Real.norm_eq_abs]
    nlinarith [sq_abs A]
  have hle := (le_abs_self _).trans (abs_real_inner_le_norm (A • x + m - A • z) n)
  rw [hn.1,mul_one,inner_sub_left,real_inner_smul_left] at hle
  apply nonneg_of_mul_nonneg_right _ hA
  linarith [hc n hn]

variable [FiniteDimensional ℝ E]

/-- Passing the fixed-radius interior sphere condition to the closed limit. -/
theorem ball_closed (hA : 0 < A) (hull : ∀ z : E, (∀ n ∈ polar D, 0 ≤ ⟪z,n⟫) → z ∈ D)
    {B : Set (E × E)} (hB : ∀ p ∈ B, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1,p.2⟫ = 0 ∧
      ∀ z : E, ‖z‖ = 1 → A ≤ ⟪z,A • p.1 + p.2⟫ → z ∈ D)
    (hx : x ∈ closure (Prod.fst '' B)) : InteriorSphere D x := by
  let C := (Metric.sphere (0:E) 1 ×ˢ Metric.sphere (0:E) 1) ∩
    {p : E × E | ⟪p.1,p.2⟫ = 0} ∩
    ⋂ n ∈ polar D, {p : E × E | 1 ≤ ⟪A • p.1 + p.2,n⟫}
  have hc : IsCompact C :=
    (((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
      (isClosed_eq (by fun_prop) continuous_const)).inter_right
      (isClosed_biInter fun _ _ => isClosed_le continuous_const (by fun_prop))
  have hs : B ⊆ C := by
    intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hB _ hp
    exact ⟨⟨by simp [h₁,h₂],h₃⟩,mem_iInter₂.mpr fun _ hn => ball_polar h₁ h₂ h₃ hA h₄ hn⟩
  obtain ⟨⟨z,m⟩,hz,rfl⟩ := closure_minimal (image_mono hs) (hc.image continuous_fst).isClosed hx
  exact polar_ball (by simpa using hz.1.1.1) (by simpa using hz.1.1.2) hz.1.2 hA
    (fun n hn => mem_iInter₂.mp hz.2 n hn) hull


variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ} {e y : E} {t₀ : ℝ}

def limitCone (J : Set ℝ) (K : ℝ → Set E) := closure (⋃ t ∈ J, K t)
def pastLift (J : Set ℝ) (M : ℝ → Set (E × E)) (t₀ : ℝ) :=
  {p | ∃ t ∈ J, t ≤ t₀ ∧ p ∈ M t}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma mem_limit {t : ℝ} (ht : t ∈ J) (hx : x ∈ K t) : x ∈ limitCone J K :=
  subset_closure (mem_iUnion₂.mpr ⟨t,ht,hx⟩)

omit [FiniteDimensional ℝ E] in
theorem Nested.limit_polar (h : Nested J K M) : polar (limitCone J K) = poles J K := by
  ext u
  constructor
  · intro hm t ht
    exact ⟨hm.1,fun x hx => hm.2 _ (mem_limit ht hx)⟩
  · intro hu
    obtain ⟨t,ht⟩ := h.exists_time
    refine ⟨(hu _ ht).1,?_⟩
    exact closure_minimal (s := ⋃ s ∈ J, K s) (t := {x | 0 ≤ ⟪x,u⟫})
      (iUnion₂_subset fun s hs x hx => (hu s hs).2 x hx)
      (isClosed_le continuous_const (by fun_prop))

theorem Nested.past_approx (h : Nested J K M) (ht : t₀ ∈ J)
    (hi : ∀ m ∈ polar (K t₀), 0 < ⟪y,m⟫)
    (hx : ∀ m ∈ polar (limitCone J K), 0 ≤ ⟪x,m⟫) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ J, t ≤ t₀ ∧ x + δ • y ∈ K t := by
  rw [h.limit_polar] at hx
  by_contra! hbad
  have hc : IsClosed {m : E | ⟪x + δ • y,m⟫ ≤ 0} := isClosed_le (by fun_prop) continuous_const
  have hex (s : ℝ) (hs : s ∈ J) : (polar (K s) ∩ {m | ⟪x + δ • y,m⟫ ≤ 0}).Nonempty := by
    let t := min s t₀
    have ht' : t ∈ J := min_rec (fun _ => hs) (fun _ => ht)
    have hneg := mt ((h.body _ ht').closedHull _) (hbad _ ht' (min_le_right _ _))
    push Not at hneg
    obtain ⟨p,hp,hmp⟩ := hneg
    exact ⟨_,polar_anti (h.nested _ ht' s hs (min_le_left _ _)) ((h.body _ ht').supports _ hp),
      hmp.le⟩
  obtain ⟨m,hm,hu⟩ := h.exists_pole_in hc hex
  change ⟪x + δ • y,m⟫ ≤ 0 at hu
  rw [inner_add_left,real_inner_smul_left] at hu
  exact (add_pos_of_nonneg_of_pos (hx m hm) (mul_pos hδ (hi _ (hm t₀ ht)))).not_ge hu

theorem Nested.limit_hull (h : Nested J K M) (z : E)
    (hz : ∀ m ∈ polar (limitCone J K), 0 ≤ ⟪z,m⟫) : z ∈ limitCone J K := by
  obtain ⟨t₀,ht⟩ := h.exists_time
  obtain ⟨y,_,ε,hε,hi⟩ := (h.body _ ht).interior
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), z + r • y ∈ ⋃ t ∈ J, K t := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨t,ht',_,hm⟩ := h.past_approx ht (fun m hs => hε.trans_le (hi m hs)) hz
      (show 0 < r from hr)
    exact mem_iUnion₂.mpr ⟨t,ht',hm⟩
  have hlim : Tendsto (fun r : ℝ => z + r • y) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun r : ℝ => z + r • y) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact mem_closure_of_tendsto hlim hmem


/-- The parametrisation covers the spherical boundary of the enclosed body. -/
def Covers (K : Set E) (M : Set (E × E)) :=
  ∀ x ∈ K, ‖x‖ = 1 → (∃ n ∈ polar K, ⟪x,n⟫ = 0) → ∃ p ∈ M, p.1 = x

end AncientSphere
