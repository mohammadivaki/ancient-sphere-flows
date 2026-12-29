module

public import AncientSphere.Coordinates

/-!
# Supporting hemispheres of a smooth convex hypersurface

A closed convex cone represents the enclosed spherical body. At each unit
boundary point the supporting functional vanishes on the radial and tangential
directions. The inward orientation fixes its sign. The segment from an
interior point to an exterior point then detects a separating tangent plane.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Type*}

/-- A spherical convex body, its boundary and the inward orientation.
The last condition only selects a side of the tangent plane at each point. -/
structure ConvexSlice (K : Set E) (P N : X → E) : Prop where
  closed : IsClosed K
  convex : Convex ℝ K
  scale : ∀ {x : E}, x ∈ K → ∀ {r : ℝ}, 0 ≤ r → r • x ∈ K
  full : (interior K).Nonempty
  boundary : range P = {x | x ∈ frontier K ∧ ‖x‖ = 1}
  unit : ∀ i, ‖N i‖ = 1
  tangent : ∀ i, ⟪P i,N i⟫ = 0
  inward : ∀ i, ∃ z ∈ K, 0 < ⟪z,N i⟫

/-- All vectors tangent to the hypersurface occur as velocities of
boundary curves. This follows from the principal coordinate charts. -/
def TangentCurves (P N : X → E) : Prop :=
  ∀ i, ∀ v : E, ⟪P i,v⟫ = 0 → ⟪N i,v⟫ = 0 →
    ∃ γ : ℝ → E, γ 0 = P i ∧ (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ range P) ∧ HasDerivAt γ v 0

namespace ConvexSlice

variable {K : Set E} {P N : X → E} {x : E} (h : ConvexSlice K P N)

include h

theorem point (i : X) : P i ∈ frontier K ∧ ‖P i‖ = 1 :=
  show P i ∈ {x | x ∈ frontier K ∧ ‖x‖ = 1} by rw [← h.boundary]; exact mem_range_self i

theorem covers : Covers K (range fun i => (P i,N i)) := by
  rintro x hx hu ⟨m,hm,ho⟩
  have hb : x ∈ frontier K :=
    (mem_frontier_iff_notMem_interior hx).mpr (fun hi => (interior_polar_positive hi hm).ne' ho)
  have he : x ∈ range P := by rw [h.boundary]; exact ⟨hb,hu⟩
  obtain ⟨i,rfl⟩ := he
  exact ⟨_,⟨i,rfl⟩,rfl⟩

variable [FiniteDimensional ℝ E]

/-- At every boundary point the supporting plane of the cone contains
the origin. The plane is defined by a unit vector in the polar. -/
theorem supporting (hx : x ∈ frontier K) : ∃ m ∈ polar K, ⟪x,m⟫ = 0 := by
  have hxK := h.closed.frontier_subset hx
  obtain ⟨f,u,hf,hK,hu⟩ := geometric_hahn_banach_of_nonempty_interior h.convex
    (convex_singleton x) (disjoint_singleton_right.mpr hx.2) h.full (singleton_nonempty x)
  have h₀ : 0 ≤ u := by simpa using hK _ (h.scale hxK (r := 0) le_rfl)
  have h₂ : 2 * f x ≤ u := by simpa using hK _ (h.scale hxK (r := 2) (by norm_num))
  have h₁ := hu x (mem_singleton x)
  have he : f x = 0 := by linarith
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hp : 0 < ‖w‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact hf ((InnerProductSpace.toDual ℝ E).symm.injective (hz.trans (map_zero _).symm))
  have hw (z : E) : ⟪z,w⟫ = f z := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨-(‖w‖⁻¹ • w),⟨by simp [norm_smul,hp.ne'],?_⟩,?_⟩
  · intro z hz
    rw [inner_neg_right,real_inner_smul_right,hw]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le
      ((hK _ hz).trans (by linarith)))
  · rw [inner_neg_right,real_inner_smul_right,hw,he,mul_zero,neg_zero]

omit [FiniteDimensional ℝ E] in
/-- The supporting plane is the tangent plane. The orientation condition
excludes its opposite unit normal. -/
theorem normal_unique (hc : TangentCurves P N) (i : X) {m : E}
    (hm : m ∈ polar K) (ho : ⟪P i,m⟫ = 0) : m = N i := by
  have hv (v : E) (hp : ⟪P i,v⟫ = 0) (hn : ⟪N i,v⟫ = 0) : ⟪v,m⟫ = 0 := by
    obtain ⟨γ,hγ,hr,hd⟩ := hc i v hp hn
    have hl : IsLocalMin (fun s => ⟪γ s,m⟫) 0 := by
      filter_upwards [hr] with s hs
      obtain ⟨j,hj⟩ := hs
      change ⟪γ 0,m⟫ ≤ ⟪γ s,m⟫
      rw [hγ,ho,← hj]
      exact hm.2 _ (h.closed.frontier_subset (h.point j).1)
    simpa using hl.hasDerivAt_eq_zero (hd.inner ℝ (hasDerivAt_const _ m))
  let c := ⟪N i,m⟫
  let v := m - c • N i
  have hp : ⟪P i,v⟫ = 0 := by simp [v,inner_sub_right,real_inner_smul_right,ho,h.tangent]
  have hn : ⟪N i,v⟫ = 0 := by
    rw [show v = m - c • N i from rfl,inner_sub_right,real_inner_smul_right,inner_self_one (h.unit i)]
    simp [c]
  have he : m = c • N i := by
    apply sub_eq_zero.mp
    change v = 0
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hn' : ⟪v,N i⟫ = 0 := by rw [real_inner_comm,hn]
    change ⟪v,m - c • N i⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,hn',hv v hp hn,mul_zero,sub_zero]
  obtain ⟨z,hz,hpos⟩ := h.inward i
  have hzm := hm.2 _ hz
  rw [he,real_inner_smul_right] at hzm
  have hc' := nonneg_of_mul_nonneg_left hzm hpos
  have hnorm := hm.1
  rw [he,norm_smul,h.unit,mul_one,Real.norm_of_nonneg hc'] at hnorm
  rw [he,hnorm,one_smul]

theorem supports (hc : TangentCurves P N) (i : X) : N i ∈ polar K := by
  obtain ⟨m,hm,ho⟩ := h.supporting (h.point i).1
  rwa [← h.normal_unique hc i hm ho]

variable [Nonempty X]

theorem proper (hc : TangentCurves P N) : (polar K).Nonempty :=
  ⟨_,h.supports hc (Classical.arbitrary X)⟩

/-- Each boundary ray has a supporting normal from the parametrization.
The origin belongs to all supporting planes. -/
theorem contact (hx : x ∈ frontier K) : ∃ i, ⟪x,N i⟫ = 0 := by
  by_cases h₀ : x = 0
  · exact ⟨Classical.arbitrary X,by simp [h₀]⟩
  have hp := norm_pos_iff.mpr h₀
  obtain ⟨m,hm,ho⟩ := h.supporting hx
  have hy : ‖x‖⁻¹ • x ∈ K := h.scale (h.closed.frontier_subset hx) (inv_pos.mpr hp).le
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := h.covers _ hy (by simp [norm_smul,hp.ne'])
    ⟨m,hm,by rw [real_inner_smul_left,ho,mul_zero]⟩
  change P i = ‖x‖⁻¹ • x at hi
  have ht := h.tangent i
  rw [hi,real_inner_smul_left] at ht
  exact ⟨i,(mul_eq_zero.mp ht).resolve_left (inv_pos.mpr hp).ne'⟩

/-- A point outside the cone violates at least one of the tangent
half-space inequalities. -/
theorem half_spaces (hc : TangentCurves P N) : x ∈ K ↔ ∀ i, 0 ≤ ⟪x,N i⟫ := by
  refine ⟨fun hx i => (h.supports hc i).2 _ hx,?_⟩
  intro hall
  by_contra hx
  obtain ⟨y,hy⟩ := h.full
  have hcross : ∃ z ∈ segment ℝ y x, z ∈ frontier K := by
    by_contra! hfront
    have hsub : segment ℝ y x ⊆ interior K ∪ Kᶜ := by
      intro z hz
      by_cases hK : z ∈ K
      · exact Or.inl (by_contra fun hi => hfront z hz ((mem_frontier_iff_notMem_interior hK).mpr hi))
      · exact Or.inr hK
    obtain ⟨_,_,hi,hn⟩ := (convex_segment y x).isPreconnected _ _ isOpen_interior
      h.closed.isOpen_compl hsub ⟨y,left_mem_segment _ _ _,hy⟩ ⟨x,right_mem_segment _ _ _,hx⟩
    exact hn (interior_subset hi)
  obtain ⟨z,⟨a,b,ha,hb,hab,rfl⟩,hz⟩ := hcross
  have ha' : 0 < a := ha.lt_of_ne (by
    intro he
    have hb' : b = 1 := by linarith
    exact hx (by simpa [← he,hb'] using h.closed.frontier_subset hz))
  obtain ⟨i,hi⟩ := h.contact hz
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at hi
  exact (add_pos_of_pos_of_nonneg
    (mul_pos ha' (interior_polar_positive hy (h.supports hc i))) (mul_nonneg hb (hall i))).ne' hi

/-- An interior point has a positive uniform margin from the supporting
great spheres. -/
theorem margin (hc : TangentCurves P N) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ m ∈ polar K, ε ≤ ⟪e,m⟫ := by
  obtain ⟨y,hy⟩ := h.full
  have hn : y ≠ 0 := by
    intro he
    obtain ⟨m,hm⟩ := h.proper hc
    have := interior_polar_positive hy hm
    simp [he] at this
  let e := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by simp [e,norm_smul,hn]
  obtain ⟨m,hm,hmin⟩ := (compact_polar K).exists_isMinOn (h.proper hc)
    (f := fun z => ⟪e,z⟫) (by fun_prop)
  refine ⟨e,he,⟪e,m⟫,?_,fun _ hz => hmin hz⟩
  rw [show e = ‖y‖⁻¹ • y from rfl,real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) (interior_polar_positive hy hm)

theorem body (hc : TangentCurves P N) : Body K (range fun i => (P i,N i)) := by
  refine ⟨?_,?_,fun _ hh => (h.half_spaces hc).2 (fun i => hh _ ⟨i,rfl⟩),
    h.proper hc,h.margin hc⟩
  · rintro _ ⟨i,rfl⟩
    exact h.closed.frontier_subset (h.point i).1
  · rintro _ ⟨i,rfl⟩
    exact h.supports hc i

end ConvexSlice

variable {n : ℕ} {K : ℝ → Set E} {P N : ℝ → X → E}
  {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ} {J : Set ℝ} {t : ℝ}

namespace PrincipalCoordinates

/-- The derivative of the immersion along a straight line in a chart. -/
private theorem straight {Y : (Fin n → ℝ) → E} (h : ContDiffAt ℝ ∞ Y 0)
    (a : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => Y (s • a)) (fderiv ℝ Y 0 a) 0 := by
  have hd : HasDerivAt (fun s : ℝ => s • a) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ hd (by simp)

theorem tangentCurves (c : PrincipalCoordinates J P N k) (ht : t ∈ J) :
    TangentCurves (P t) (N t) := by
  intro i v hp hn
  obtain ⟨ψ,U,hψ,hU,hP,_,hder,_⟩ := c t ht i
  let a := fun j => ⟪v,U j⟫
  have he : fderiv ℝ (P t ∘ ψ) 0 a = v := by
    have hh := congrArg (fderiv ℝ (P t ∘ ψ) 0) ((Pi.basisFun ℝ (Fin n)).sum_repr a).symm
    rw [hh]
    simpa only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,hder,a] using
      (hU.expand v hp hn).symm
  refine ⟨fun s => P t (ψ (s • a)),by simp [hψ],Eventually.of_forall (fun _ => ⟨_,rfl⟩),?_⟩
  exact he ▸ straight hP a

/-- The support inequalities at two points give a nonpositive pairing
of the differences of their positions and inward normals. Differentiating
along a principal direction gives the nonnegativity of its curvature. -/
theorem curvature_nonneg [FiniteDimensional ℝ E] (c : PrincipalCoordinates J P N k)
    (ht : t ∈ J) (h : ConvexSlice (K t) (P t) (N t)) (i : X) (j : Fin n) : 0 ≤ k t i j := by
  obtain ⟨ψ,U,hψ,hU,hP,hN,hp,hn⟩ := c t ht i
  have ha := straight hP (Pi.single j 1)
  have hb := straight hN (Pi.single j 1)
  rw [hp] at ha
  rw [hn] at hb
  have hlim := ha.tendsto_slope_zero.inner (𝕜 := ℝ) hb.tendsto_slope_zero
  have hh (x y : X) : 0 ≤ ⟪P t x,N t y⟫ :=
    (h.supports (c.tangentCurves ht) y).2 _ (h.closed.frontier_subset (h.point x).1)
  have hi : ⟪U j,-k t i j • U j⟫ ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards with s
    simp only [Function.comp_apply,zero_add,zero_smul,hψ,real_inner_smul_left,
      real_inner_smul_right,← mul_assoc]
    apply mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,h.tangent,h.tangent]
    linarith [hh (ψ (s • Pi.single j 1)) i,hh i (ψ (s • Pi.single j 1))]
  rw [real_inner_smul_right,inner_self_one (hU.ortho.1 j),mul_one] at hi
  exact neg_nonpos.mp hi

end PrincipalCoordinates

variable [TopologicalSpace X]

/-- A convex solution in material coordinates. Convexity refers to the
enclosed bodies and the orientation of N refers to their interior. -/
structure ConvexSolution (F : (Fin n → ℝ) → ℝ) (K : ℝ → Set E)
    (P N : ℝ → X → E) (k : ℝ → X → Fin n → ℝ) : Prop where
  position : ContinuousOn (Function.uncurry P) (Round.times (diag F) ×ˢ univ)
  normal : ContinuousOn (Function.uncurry N) (Round.times (diag F) ×ˢ univ)
  normal_time : ∀ t ∈ Round.times (diag F), ∀ z, DifferentiableAt ℝ (fun s => N s z) t
  slices : ∀ t ∈ Round.times (diag F), ConvexSlice (K t) (P t) (N t)
  injective : ∀ t ∈ Round.times (diag F), Function.Injective (P t)
  defining : ∀ t ∈ Round.times (diag F), ∀ i, DefinedAt P N t i
  ordered : ∀ t ∈ Round.times (diag F), ∀ i, Monotone (k t i)
  kc : ContinuousOn (Function.uncurry k) (Round.times (diag F) ×ˢ univ)
  charts : PrincipalCoordinates (Round.times (diag F)) P N k
  motion : ∀ t ∈ Round.times (diag F), ∀ z,
    HasDerivAt (fun s => P s z) (F (k t z) • N t z) t

theorem ConvexSolution.classical [FiniteDimensional ℝ E] [Nonempty X]
    (f : ConvexSolution F K P N k) : ClassicalSolution F K P N k where
  position := f.position
  normal := f.normal
  normal_time := f.normal_time
  sphere := fun t ht i => ((f.slices t ht).point i).2
  unit := fun t ht => (f.slices t ht).unit
  tangent := fun t ht => (f.slices t ht).tangent
  body := fun t ht => (f.slices t ht).body (f.charts.tangentCurves ht)
  covers := fun t ht => (f.slices t ht).covers
  convex := fun t ht => f.charts.curvature_nonneg ht (f.slices t ht)
  injective := f.injective
  defining := f.defining
  ordered := f.ordered
  kc := f.kc
  charts := f.charts
  motion := f.motion

open Real

/-- Theorem 1.2 for the spherical boundaries of closed convex cones. -/
theorem theorem_1_2_convex [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X] [Nonempty X]
    (dim : Module.finrank ℝ E = n+2) (hF : Speed F) (f : ConvexSolution F K P N k)
    (hH : pastLimsup F k < ⊤)
    (reg : (∀ t ∈ Round.times (diag F), ∀ z i, 0 < k t z i) ∨ ContDiffOn ℝ 1 F (Ici 0)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ t ∈ Round.times (diag F),
      ∃ r ∈ Ioc (0:ℝ) (π/2), range (P t) = geodesicSphere e r :=
  theorem_1_2_coordinates dim hF f.classical hH reg

end AncientSphere
