module

public import AncientSphere.Barrier
public import AncientSphere.Graph

/-!
# The scalar equation for polar graphs

The support inequality has equality at the point of contact. Differentiating
in space identifies the radial component of the unit normal. Differentiating
in time compares the two parametrizations without choosing material labels
that vary differentiably with the graph.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph

/-- Outward meridian direction in the polar chart with pole e. -/
def meridian (e x : E) (r : ℝ) : E := (-sin r) • e + cos r • x

variable {u : E → ℝ} {e x m : E} {r : ℝ}

theorem arc_deriv (x v : E) (s : ℝ) :
    HasDerivAt (arc x v) (meridian x v s) s :=
  ((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const v)

@[simp] theorem meridian_zero (x v : E) : meridian x v 0 = v := by
  simp [meridian]

theorem meridian_norm_sq (he : ‖e‖ = 1) (hx : x ∈ equator e) :
    ‖meridian e x r‖ ^ 2 = 1 := by
  have hex : ⟪e,x⟫ = 0 := by rw [real_inner_comm, hx.2]
  rw [meridian,norm_add_sq_real,real_inner_smul_left, real_inner_smul_right,
    hex, norm_smul, norm_smul, he, hx.1, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs,sq_abs]
  linarith [sin_sq_add_cos_sq r]

/-- First variation of the support condition along every great circle of the equator. -/
theorem spatial_contact (hx : x ∈ equator e)
    (hs : ∀ z ∈ equator e, 0 ≤ ⟪arc e z (u z),m⟫)
    (hz : ⟪arc e x (u x),m⟫ = 0)
    {v : E} (hv : direction e x v) (hd : DifferentiableAt ℝ (along u x v) 0) :
    grad u x v * ⟪meridian e x (u x),m⟫ + sin (u x) * ⟪v,m⟫ = 0 := by
  let f := fun s => arc e (arc x v s) (along u x v s)
  have hloc : IsLocalMin (fun s => ⟪f s,m⟫) 0 := by
    apply Eventually.of_forall
    intro s
    change ⟪f 0,m⟫ ≤ ⟪f s,m⟫
    have h0 : f 0 = arc e x (u x) := by simp [f,along]
    rw [h0,hz]
    exact hs _ (arc_mem hx hv s)
  have df := (hd.hasDerivAt.cos.smul_const e).add
    (hd.hasDerivAt.sin.smul (arc_deriv x v 0))
  have dg := hloc.hasDerivAt_eq_zero (df.inner ℝ (hasDerivAt_const _ m))
  simp only [show along u x v 0 = u x by simp [along], arc_zero, meridian_zero,
    inner_add_left,real_inner_smul_left,inner_zero_right,zero_add] at dg
  rw [grad,meridian,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith

/-- The projections on the pole and on the direction of the polar chart
are the corresponding components of the radial projection. -/
theorem pole_components (hz : ⟪arc e x r,m⟫ = 0) :
    ⟪e,m⟫ = -sin r * ⟪meridian e x r,m⟫ ∧
    ⟪x,m⟫ = cos r * ⟪meridian e x r,m⟫ := by
  rw [arc,inner_add_left,real_inner_smul_left,real_inner_smul_left] at hz
  rw [meridian,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  constructor
  · linear_combination cos r * hz - ⟪e,m⟫ * (sin_sq_add_cos_sq r)
  · linear_combination sin r * hz - ⟪x,m⟫ * (sin_sq_add_cos_sq r)

private theorem attained {w : E} (hwe : ⟪w,e⟫ = 0) (hxw : ⟪x,w⟫ = 0)
    (hne : ∃ v, direction e x v) :
    ∃ v, direction e x v ∧ ⟪v,w⟫ ^ 2 = ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · obtain ⟨v,hv⟩ := hne
    exact ⟨v,hv,by simp [hw]⟩
  have hp := norm_pos_iff.mpr hw
  refine ⟨‖w‖⁻¹ • w, ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · simp [norm_smul,inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_left,hwe,mul_zero]
  · rw [real_inner_smul_right,hxw,mul_zero]
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp


theorem grad_sq_eq {g : ℝ} (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hm : ‖m‖ = 1) (hz : ⟪arc e x (u x),m⟫ = 0)
    (hc : ⟪meridian e x (u x),m⟫ < 0)
    (hne : ∃ v, direction e x v)
    (hg : g = ⨆ v : {v // direction e x v}, (grad u x v.val)^2)
    (hd : ∀ v, direction e x v →
      grad u x v * ⟪meridian e x (u x),m⟫ + sin (u x) * ⟪v,m⟫ = 0) :
    g = (sin (u x))^2 * (1 - ⟪meridian e x (u x),m⟫^2) /
      ⟪meridian e x (u x),m⟫^2 := by
  let c := ⟪meridian e x (u x),m⟫
  let w := m - c • meridian e x (u x)
  have hc' : 0 < c ^ 2 := sq_pos_of_ne_zero hc.ne
  have hw : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [show w = m - c • meridian e x (u x) from rfl, norm_sub_sq_real,
      norm_smul,mul_pow,meridian_norm_sq he hx,hm,real_inner_smul_right,
      real_inner_comm _ m,Real.norm_eq_abs,sq_abs]
    unfold c
    ring
  have hwe : ⟪w,e⟫ = 0 := by
    rw [show w = m - c • meridian e x (u x) from rfl,
      inner_sub_left,real_inner_smul_left,meridian,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,inner_self_one he,hx.2,real_inner_comm _ m,
      (pole_components hz).1]
    unfold c
    ring
  have hxw : ⟪x,w⟫ = 0 := by
    rw [show w = m - c • meridian e x (u x) from rfl,
      inner_sub_right,real_inner_smul_right,meridian,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,inner_self_one hx.1,hx.2,(pole_components hz).2]
    unfold c
    ring
  have hproj (v : E) (hv : direction e x v) :
      grad u x v ^ 2 = (sin (u x)) ^ 2 * ⟪v,w⟫ ^ 2 / c ^ 2 := by
    have hvx : ⟪v,x⟫ = 0 := by rw [real_inner_comm,hv.2]
    have hvw : ⟪v,w⟫ = ⟪v,m⟫ := by
      simp only [w, inner_sub_right,real_inner_smul_right,meridian,
        inner_add_right,hv.1.2,hvx,mul_zero,add_zero,sub_zero]
    rw [eq_div_iff hc'.ne', ← mul_pow, hvw]
    have heq : grad u x v * c = -(sin (u x) * ⟪v,m⟫) := eq_neg_of_add_eq_zero_left (hd v hv)
    rw [heq, neg_sq, mul_pow]
  have : Nonempty {v // direction e x v} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  rw [hg]
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro v
    rw [hproj v.val v.property]
    apply div_le_div_of_nonneg_right _ hc'.le
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hC := abs_real_inner_le_norm v.val w
    rw [v.property.1.1,one_mul] at hC
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hC 2
    rw [sq_abs,hw] at hsq
    exact hsq
  · intro b hb
    obtain ⟨v,hv,heq⟩ := attained hwe hxw hne
    refine ⟨⟨v,hv⟩,?_⟩
    change b < grad u x v ^ 2
    rw [hproj v hv,heq,hw]
    exact hb

/-- The polar component of the inward normal is the negative reciprocal of v. -/
theorem normal_component {g : ℝ} (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hr : u x ∈ Ioo (0:ℝ) π) (hm : ‖m‖ = 1)
    (hs : ∀ z ∈ equator e, 0 ≤ ⟪arc e z (u z),m⟫)
    (hz : ⟪arc e x (u x),m⟫ = 0)
    (hp : 0 < ⟪e,m⟫)
    (hne : ∃ v, direction e x v)
    (hg : g = ⨆ v : {v // direction e x v}, (grad u x v.val)^2)
    (hd : ∀ v, direction e x v → DifferentiableAt ℝ (along u x v) 0) :
    ⟪meridian e x (u x),m⟫ = -1 / slopeFactor (u x) g := by
  let c := ⟪meridian e x (u x),m⟫
  have hsin := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hc : c < 0 := by
    rw [(pole_components hz).1] at hp
    by_contra! hbad
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsin.le) hbad)
  have hgs := grad_sq_eq he hx hm hz hc hne hg (fun v hv => spatial_contact hx hs hz hv (hd v hv))
  have hsquare : sin (u x) ^ 2 + g = (sin (u x) / (-c)) ^ 2 := by
    rw [hgs,div_pow,neg_sq]
    change sin (u x) ^ 2 + sin (u x) ^ 2 * (1 - c ^ 2) / c ^ 2 = _
    field_simp [hc.ne]
    ring
  have hp' : 0 < -c := neg_pos.mpr hc
  change c = _
  rw [slopeFactor,hsquare,Real.sqrt_sq (div_pos hsin hp').le]
  field_simp


end Graph

open AncientSphere.Graph

namespace OuterGeometry

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {F : (Fin n → ℝ) → ℝ}
  {M : ℝ → Set (E × E)} {K : ℝ → Set E} {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ}
  {e x : E} {r : ℝ → ℝ} {y : X} {t : ℝ} {L : E ≃ₗᵢ[ℝ] E}

theorem polar_time (h : OuterGeometry F M P N k)
    (bd : ∀ s ∈ Round.times (diag F), Body (K s) (M s))
    (ht : t ∈ Round.times (diag F))
    (hr : DifferentiableAt ℝ r t)
    (hN : DifferentiableAt ℝ (fun s => N s y) t)
    (heq : L (arc e x (r t)) = P t y)
    (hmem : ∀ᶠ s in 𝓝 t, L (arc e x (r s)) ∈ K s) :
    deriv r t * ⟪L (meridian e x (r t)), N t y⟫ = F (k t y) := by
  let Y := fun s => L (arc e x (r s))
  have hd : HasDerivAt Y (deriv r t • L (meridian e x (r t))) t := by
    have H := (hr.hasDerivAt.cos.smul_const (L e)).add (hr.hasDerivAt.sin.smul_const (L x))
    have he : Y = (fun s => cos (r s) • L e) + (fun s => sin (r s) • L x) := by
      ext s
      simp [Y,arc]
    rw [he]
    convert H using 1
    simp only [meridian, map_add, map_smul, smul_add, smul_smul]
    module
  have hm : IsLocalMin (fun s => ⟪Y s - P s y,N s y⟫) t := by
    have hneigh := (Round.times_open _).eventually_mem ht
    apply (hmem.and hneigh).mono
    rintro s ⟨hys,hs⟩
    change ⟪Y t - P t y,N t y⟫ ≤ ⟪Y s - P s y,N s y⟫
    have hP : (P s y,N s y) ∈ M s := by rw [h.image s hs]; exact ⟨y,rfl⟩
    rw [show Y t = P t y from heq, sub_self, inner_zero_left,
      inner_sub_left, h.orth _ hs, sub_zero]
    exact ((bd s hs).supports _ hP).2 _ hys
  have he := hm.hasDerivAt_eq_zero ((hd.sub (h.motion _ ht y)).inner ℝ hN.hasDerivAt)
  simp only [Pi.sub_apply,show Y t = P t y from heq,sub_self,inner_zero_left,
    inner_sub_left,real_inner_smul_left,inner_self_one (h.normal _ ht y),mul_one] at he
  linarith


theorem polar_normal (h : OuterGeometry F M P N k)
    (bd : Body (K t) (M t)) (ht : t ∈ Round.times (diag F))
    (he : ‖e‖ = 1) (hx : x ∈ equator e)
    {u : E → ℝ} {g : ℝ} (hr : u x ∈ Ioo (0:ℝ) π)
    (heq : L (arc e x (u x)) = P t y)
    (hmem : ∀ z ∈ equator e, L (arc e z (u z)) ∈ K t)
    (hp : 0 < ⟪L e,N t y⟫)
    (hne : ∃ v, direction e x v)
    (hg : g = ⨆ v : {v // direction e x v}, (grad u x v.val)^2)
    (hd : ∀ v, direction e x v → DifferentiableAt ℝ (along u x v) 0) :
    ⟪L (meridian e x (u x)),N t y⟫ = -1 / slopeFactor (u x) g := by
  have hP : (P t y,N t y) ∈ M t := by rw [h.image t ht]; exact ⟨y,rfl⟩
  rw [L.inner_map_eq_flip] at hp ⊢
  apply normal_component he hx hr _ _ _ hp hne hg hd
  · rw [L.symm.norm_map,h.normal _ ht]
  · intro z hz
    rw [← L.inner_map_eq_flip]
    exact (bd.supports _ hP).2 _ (hmem z hz)
  · rw [← L.inner_map_eq_flip, heq, h.orth _ ht]

/-- Equation (2.5) from the geometric normal velocity law (1.1). -/
theorem polar_pde (h : OuterGeometry F M P N k)
    (bd : ∀ s ∈ Round.times (diag F), Body (K s) (M s))
    (ht : t ∈ Round.times (diag F))
    (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hr : DifferentiableAt ℝ r t)
    (hN : DifferentiableAt ℝ (fun s => N s y) t)
    (heq : L (arc e x (r t)) = P t y)
    (hmem : ∀ᶠ s in 𝓝 t, L (arc e x (r s)) ∈ K s)
    {u : E → ℝ} {g : ℝ} (hur : u x = r t) (hrange : r t ∈ Ioo (0:ℝ) π)
    (hgraph : ∀ z ∈ equator e, L (arc e z (u z)) ∈ K t)
    (hp : 0 < ⟪L e,N t y⟫)
    (hne : ∃ v, direction e x v)
    (hg : g = ⨆ v : {v // direction e x v}, (grad u x v.val)^2)
    (hd : ∀ v, direction e x v → DifferentiableAt ℝ (along u x v) 0) :
    HasDerivAt r (- F (k t y) * slopeFactor (r t) g) t := by
  have hn := h.polar_normal (bd t ht) ht he hx (hur.symm ▸ hrange)
    (by rwa [hur]) hgraph hp hne hg hd
  rw [hur] at hn
  have hm := h.polar_time bd ht hr hN heq hmem
  rw [hn, ← mul_div_assoc] at hm
  have hg0 : 0 ≤ g := by
    rw [hg]
    obtain ⟨v,hv⟩ := hne
    exact Real.iSup_nonneg (fun _ => sq_nonneg _)
  have hpos := zero_lt_one.trans_le (factor_one
    (Real.sin_pos_of_pos_of_lt_pi hrange.1 hrange.2) hg0)
  rw [div_eq_iff hpos.ne'] at hm
  convert hr.hasDerivAt using 1
  linarith

end OuterGeometry
end AncientSphere

