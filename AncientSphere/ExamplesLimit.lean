module

public import AncientSphere.ExamplesEquations

/-!
# Hausdorff limits in Section 7

We compare points with the same azimuth. In inverse gnomonic coordinates
the height above the equator is the arctangent of the reciprocal planar
radius. On the Angenent ovals the reciprocal radius tends uniformly to
`2 |cos θ| / π`, including at the azimuths of the vertices of the lune.
For the ellipses the reciprocal radius tends uniformly to zero.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace AncientSphere.Examples

/-- The actual curve on the sphere at time t. -/
def curve (R : Radius) (t : ℝ) : Set Point := range (graphPoint R t)

/-- The boundary relative to the unit sphere of a closed region. -/
def boundary (S : Set Point) := S ∩ closure (sphere \ S)

private def meridian (θ h : ℝ) : Point :=
  (cos (arctan h) * cos θ, cos (arctan h) * sin θ, sin (arctan h))

private lemma graph_eq_meridian {R : Radius} {t θ : ℝ} (hr : 0 < R (t,θ)) :
    graphPoint R t θ = meridian θ (R (t,θ))⁻¹ := by
  rw [graphPoint,gnomonic_polar,meridian,arctan_inv_of_pos hr,
    cos_pi_div_two_sub,sin_pi_div_two_sub]

private lemma meridian_dist (θ a b : ℝ) :
    dist (meridian θ a) (meridian θ b) ≤ |a-b| := by
  have hd : |arctan a - arctan b| ≤ |a-b| := by
    have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := arctan) (f' := fun x => 1 / (1 + x^2)) (C := 1)
      (fun z _ => (hasDerivAt_arctan z).hasDerivWithinAt)
      (fun z _ => by
        rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg z]) (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using hh
  have hcos (y : ℝ) (hy : |y| ≤ 1) :
      dist (cos (arctan a) * y) (cos (arctan b) * y) ≤ |a-b| := by
    rw [Real.dist_eq,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans
      ((abs_cos_sub_cos_le _ _).trans hd)
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le (hcos _ (abs_cos_le_one θ)) (max_le (hcos _ (abs_sin_le_one θ))
    (by rw [Real.dist_eq]; exact (abs_sin_sub_sin_le _ _).trans hd))

private lemma meridian_range (f : ℝ → ℝ)
    (hf : ∀ a : ℝ, 0 ≤ a → ∀ u, f (a*u) = a * f u) :
    range (fun θ => meridian θ (f (cos θ))) = {z : Point | z ∈ sphere ∧ z.2.2 = f z.1} := by
  ext z
  constructor
  · rintro ⟨θ,rfl⟩
    let h := f (cos θ)
    refine ⟨?_,?_⟩
    · change (cos (arctan h) * cos θ)^2 + (cos (arctan h) * sin θ)^2 +
        sin (arctan h)^2 = 1
      linear_combination cos (arctan h)^2 * cos_sq_add_sin_sq θ +
        cos_sq_add_sin_sq (arctan h)
    · change sin (arctan h) = f (cos (arctan h) * cos θ)
      rw [hf _ (cos_arctan_pos _).le,cos_arctan,sin_arctan,one_div,inv_mul_eq_div]
  · rintro ⟨hz,hf'⟩
    change z.1^2 + z.2.1^2 + z.2.2^2 = 1 at hz
    let w : ℂ := ⟨z.1,z.2.1⟩
    have hw : w ≠ 0 := by
      intro hw0
      have h₁ : z.1 = 0 := congrArg Complex.re hw0
      have h₂ : z.2.1 = 0 := congrArg Complex.im hw0
      have hzero : f 0 = 0 := by simpa using hf 0 le_rfl 0
      simp [hf',h₁,h₂,hzero] at hz
    have hn := norm_pos_iff.mpr hw
    have hw2 : ‖w‖ ^ 2 + z.2.2 ^ 2 = 1 := by
      rw [Complex.norm_def,sq_sqrt (Complex.normSq_nonneg _),Complex.normSq_apply]
      simpa only [w,sq] using hz
    have hf'' : f (cos w.arg) = z.2.2 / ‖w‖ := by
      rw [Complex.cos_arg hw,div_eq_inv_mul,hf _ (inv_pos.mpr hn).le,inv_mul_eq_div,hf']
    have hs : √(1 + (z.2.2 / ‖w‖)^2) = 1 / ‖w‖ := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp
      linarith
    refine ⟨w.arg,?_⟩
    change meridian w.arg (f (cos w.arg)) = z
    rw [meridian,hf'',sin_arctan,cos_arctan,hs,Complex.cos_arg hw,Complex.sin_arg w]
    simp only [one_div,one_mul,mul_div_cancel₀ _ hn.ne',div_inv_eq_mul,div_mul_cancel₀ _ hn.ne']
    rfl

private lemma meridian_boundary (f : ℝ → ℝ) (hc : Continuous f)
    (hf : ∀ a : ℝ, 0 ≤ a → ∀ u, f (a*u) = a * f u) :
    boundary {z : Point | z ∈ sphere ∧ f z.1 ≤ z.2.2} =
      range (fun θ => meridian θ (f (cos θ))) := by
  rw [meridian_range f hf]
  ext z
  constructor
  · rintro ⟨⟨hz,hz'⟩,hcl⟩
    refine ⟨hz,le_antisymm ?_ hz'⟩
    have hs : IsClosed {w : Point | w.2.2 ≤ f w.1} := isClosed_le (by fun_prop) (by fun_prop)
    have sub : sphere \ {w : Point | w ∈ sphere ∧ f w.1 ≤ w.2.2} ⊆ {w : Point | w.2.2 ≤ f w.1} :=
      fun w hw => le_of_not_ge (fun hw' => hw.2 ⟨hw.1,hw'⟩)
    exact closure_minimal sub hs hcl
  · rintro ⟨hz,hz'⟩
    refine ⟨⟨hz,hz'.ge⟩,?_⟩
    let L := fun r => √(z.1^2 + z.2.1^2 + (z.2.2-r)^2)
    let W := fun r => (z.1 / L r,z.2.1 / L r,(z.2.2-r)/L r)
    change z.1^2 + z.2.1^2 + z.2.2^2 = 1 at hz
    have hL : L 0 = 1 := by simp [L,hz]
    have hw : W 0 = z := by simp [W,hL]
    have hW : ContinuousAt W 0 := by unfold W; fun_prop (disch := simp [hL])
    have ht : Tendsto W (𝓝[>] 0) (𝓝 z) := by
      simpa only [hw] using (hW.continuousWithinAt (s := Ioi 0)).tendsto
    have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < L r :=
      (show ContinuousAt L 0 by unfold L; fun_prop).eventually (lt_mem_nhds (by rw [hL]; norm_num))
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,hpos.filter_mono nhdsWithin_le_nhds] with r hr hrr
    change 0 < r at hr
    constructor
    · simp only [W,sphere,mem_ofPred_eq,div_pow]
      field_simp
      unfold L
      rw [sq_sqrt (by positivity)]
    · intro H
      have hh : f (z.1 / L r) ≤ (z.2.2-r)/L r := H.2
      rw [div_eq_inv_mul,hf _ (inv_pos.mpr hrr).le,inv_mul_eq_div,← hz',
        div_le_div_iff_of_pos_right hrr] at hh
      linarith

private lemma hausdorff_of_reciprocal {R : Radius} {S : Set Point} (f : ℝ → ℝ)
    (hs : S = range (fun θ => meridian θ (f (cos θ))))
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atBot, ∀ θ : ℝ, 0 < R (t,θ) ∧
      |(R (t,θ))⁻¹ - f (cos θ)| ≤ ε) :
    Tendsto (fun t => Metric.hausdorffDist (curve R t) S) atBot (𝓝 0) := by
  rw [hs]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hd _ (half_pos hε)] with t ht
  have hh (θ : ℝ) : dist (graphPoint R t θ) (meridian θ (f (cos θ))) ≤ ε/2 := by
    rw [graph_eq_meridian (ht θ).1]
    exact (meridian_dist _ _ _).trans (ht θ).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.hausdorffDist_nonneg]
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_)
    (half_lt_self hε)
  · rintro _ ⟨θ,rfl⟩
    exact ⟨_,⟨θ,rfl⟩,hh θ⟩
  · rintro _ ⟨θ,rfl⟩
    exact ⟨_,⟨θ,rfl⟩,(dist_comm _ _).le.trans (hh θ)⟩

private lemma oval_reciprocal {R : Radius} (h : Ancient oval ovalCurvature strip Eq71 R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atBot, ∀ θ : ℝ, 0 < R (t,θ) ∧
      |(R (t,θ))⁻¹ - |cos θ| / (π/2)| ≤ ε := by
  let a := π/2
  have ha : 0 < a := pi_div_two_pos
  let b := a / (1 + a * ε)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < a := div_lt_self ha (by nlinarith)
  have hcos : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hb'⟩
  have hlim := tendsto_exp_atBot.mul_const (cosh (1 / ε))
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually_lt_const hcos,eventually_lt_atBot (0:ℝ)] with t ht ht'
  intro θ
  let r := R (t,θ)
  obtain ⟨hr,hx,he⟩ := (h t ht' θ).1
  change 0 < r at hr
  refine ⟨hr,?_⟩
  have hxa : r * |cos θ| < a := by
    rw [← abs_of_pos hr,← abs_mul]
    exact abs_lt.mpr hx
  have hnon : 0 ≤ r⁻¹ - |cos θ| / a := by
    rw [sub_nonneg,div_le_iff₀ ha,inv_mul_eq_div,le_div_iff₀ hr,mul_comm]
    exact hxa.le
  rw [abs_of_nonneg hnon]
  by_contra! hlarge
  have hupper : r * |cos θ| + r * (a * ε) < a := by
    change ε < r⁻¹ - |cos θ| / a at hlarge
    rw [lt_sub_iff_add_lt,← one_div,lt_div_iff₀ hr] at hlarge
    field_simp at hlarge
    linarith
  have hx' : |r * cos θ| ≤ b := by
    rw [abs_mul,abs_of_pos hr]
    exact (le_div_iff₀ (by positivity : 0 < 1 + a * ε)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hr.le (abs_cos_le_one θ)) (mul_pos ha hε).le])
  have hy : |r * sin θ| ≤ 1 / ε := by
    rw [abs_mul,abs_of_pos hr]
    refine (mul_le_of_le_one_right hr.le (abs_sin_le_one θ)).trans ?_
    apply (le_div_iff₀ hε).mpr
    apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_nonneg hr.le (abs_nonneg (cos θ))]
  have hh : cos b ≤ cos (r * cos θ) := by
    rw [← cos_abs (r * cos θ)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by unfold a at hb'; linarith [pi_pos]) hx'
  have hy' : cosh (r * sin θ) ≤ cosh (1 / ε) :=
    cosh_le_cosh.mpr (hy.trans (le_abs_self _))
  have heq : exp t * cosh (r * sin θ) = cos (r * cos θ) := sub_eq_zero.mp he
  exact ht.not_ge (hh.trans (heq.ge.trans (mul_le_mul_of_nonneg_left hy' (exp_pos _).le)))

/-- The two great semicircles bounding the lune, including their common vertices. -/
theorem lune_boundary :
    boundary lune = {z : Point | z ∈ sphere ∧ |z.1| = π/2 * z.2.2} := by
  let f := fun u : ℝ => |u| / (π/2)
  have hf (a : ℝ) (ha : 0 ≤ a) (u : ℝ) : f (a*u) = a * f u := by
    simp [f,abs_mul,abs_of_nonneg ha,mul_div_assoc]
  have he : lune = {z : Point | z ∈ sphere ∧ f z.1 ≤ z.2.2} := by
    ext z
    simp only [lune,mem_ofPred_eq,f,div_le_iff₀ pi_div_two_pos,mul_comm (π/2)]
  rw [he,meridian_boundary f (by unfold f; fun_prop) hf,meridian_range f hf]
  ext z
  simp only [mem_ofPred_eq,f,eq_div_iff pi_div_two_pos.ne',mul_comm (π/2)]
  exact and_congr_right (fun _ => eq_comm)

/-- Example 7.1. The inverse gnomonic images of the Angenent ovals
converge in Hausdorff distance to the boundary of the lune. -/
theorem oval_boundary_limit {R : Radius} (h : Ancient oval ovalCurvature strip Eq71 R) :
    Tendsto (fun t => Metric.hausdorffDist (curve R t) (boundary lune)) atBot (𝓝 0) := by
  apply hausdorff_of_reciprocal (fun u => |u| / (π/2)) _ (oval_reciprocal h)
  rw [lune_boundary,meridian_range (fun u => |u| / (π/2)) (by
    intro a ha u
    simp [abs_mul,abs_of_nonneg ha,mul_div_assoc])]
  ext z
  simp only [mem_ofPred_eq,eq_div_iff pi_div_two_pos.ne',mul_comm (π/2)]
  exact and_congr_right (fun _ => eq_comm)

private lemma ellipse_reciprocal {R : Radius}
    (h : Ancient ellipse ellipseCurvature univ Eq72 R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atBot, ∀ θ : ℝ, 0 < R (t,θ) ∧ |(R (t,θ))⁻¹ - 0| ≤ ε := by
  have he := ellipse_equator (1 / √(1 + (1 / ε)^2)) (by positivity)
  filter_upwards [he,eventually_lt_atBot (0:ℝ)] with t ht ht'
  intro θ
  let r := R (t,θ)
  obtain ⟨hr,_,hF⟩ := (h t ht' θ).1
  have hh := (ht _ _ hF).2
  change 1 / √(1 + ((r * cos θ)^2 + (r * sin θ)^2)) < _ at hh
  have heq : (r * cos θ)^2 + (r * sin θ)^2 = r^2 := by
    linear_combination r^2 * cos_sq_add_sin_sq θ
  rw [heq] at hh
  have hlt : 1 / ε < r := by
    by_contra! hle
    have hu := sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hr.le hle 2) 1)
    exact hh.not_ge (one_div_le_one_div_of_le (by positivity) hu)
  refine ⟨hr,?_⟩
  rw [sub_zero,abs_of_pos (inv_pos.mpr hr),inv_le_iff_one_le_mul₀ hr,mul_comm]
  exact ((div_lt_iff₀ hε).mp hlt).le

theorem hemisphere_boundary :
    boundary hemisphere = {z : Point | z ∈ sphere ∧ z.2.2 = 0} := by
  have hf (a : ℝ) (_ : 0 ≤ a) (u : ℝ) : (0 : ℝ) = a * 0 := (mul_zero _).symm
  exact (meridian_boundary (fun _ => 0) continuous_const hf).trans
    (meridian_range (fun _ => 0) hf)

/-- Example 7.2. The projected ellipses converge in Hausdorff distance to the equator. -/
theorem ellipse_boundary_limit {R : Radius}
    (h : Ancient ellipse ellipseCurvature univ Eq72 R) :
    Tendsto (fun t => Metric.hausdorffDist (curve R t) (boundary hemisphere)) atBot (𝓝 0) := by
  apply hausdorff_of_reciprocal (fun _ => 0) _ (ellipse_reciprocal h)
  exact meridian_boundary (fun _ => 0) continuous_const (fun _ _ _ => (mul_zero _).symm)

end AncientSphere.Examples
