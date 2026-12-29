module

public import AncientSphere.ExamplesFlows

/-!
# Geometry and backward limits of the examples in Section 7

We use homogeneous coordinates in the northern hemisphere. A geodesic circle
is a plane section and a geodesic segment is parametrized by positive linear
combinations of its endpoints, followed by normalization.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace AncientSphere.Examples

abbrev Point := ℝ × ℝ × ℝ

def sphere : Set Point := {z | z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 = 1}

def gnomonic (x y : ℝ) : Point :=
  let d := √(1 + (x ^ 2 + y ^ 2))
  (x / d, y / d, 1 / d)

theorem gnomonic_in_sphere (x y : ℝ) : gnomonic x y ∈ sphere := by
  simp only [gnomonic, sphere, mem_ofPred_eq, div_pow]
  rw [sq_sqrt (by positivity)]
  field_simp
  ring

theorem gnomonic_polar (r θ : ℝ) :
    gnomonic (r * cos θ) (r * sin θ) =
    (sin (arctan r) * cos θ, sin (arctan r) * sin θ, cos (arctan r)) := by
  have hh : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ
  simp only [gnomonic, hh, sin_arctan, cos_arctan, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

def planarBody (F : Level) (U : Set ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ U ∧ F t z.1 z.2 ≤ 0}

def body (F : Level) (U : Set ℝ) (t : ℝ) : Set Point :=
  {z | z ∈ sphere ∧ 0 < z.2.2 ∧ (z.1 / z.2.2, z.2.1 / z.2.2) ∈ planarBody F U t}

def sphericalConvex (S : Set Point) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
    a • x + b • y ∈ sphere → a • x + b • y ∈ S


theorem project_convex {F : Level} {U : Set ℝ} {t : ℝ}
    (h : Convex ℝ (planarBody F U t)) : sphericalConvex (body F U t) := by
  rintro x ⟨_, hx, hX⟩ y ⟨_, hy, hY⟩ a b ha hb hab hs
  have hd : 0 < a * x.2.2 + b * y.2.2 := by
    rcases eq_or_lt_of_le ha with he | hp
    · rw [← he, zero_mul, zero_add]
      exact mul_pos (by linarith) hy
    exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb hy.le)
  let d := a * x.2.2 + b * y.2.2
  have hsum : a * x.2.2 / d + b * y.2.2 / d = 1 := by
    rw [← add_div]
    exact div_self hd.ne'
  have he := h hX hY (div_nonneg (mul_nonneg ha hx.le) hd.le)
    (div_nonneg (mul_nonneg hb hy.le) hd.le) hsum
  refine ⟨hs, hd, ?_⟩
  convert! he using 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp

private theorem cos_concave : ConcaveOn ℝ strip cos := by
  refine concaveOn_of_deriv2_nonpos (convex_Ioo _ _) continuous_cos.continuousOn
    differentiable_cos.differentiableOn ?_ ?_
  · rw [Real.deriv_cos']
    fun_prop
  · intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_cos']
    change deriv (-sin) x ≤ 0
    rw [(hasDerivAt_sin x).neg.deriv]
    exact neg_nonpos.mpr (cos_pos_of_mem_Ioo (interior_subset hx)).le

private theorem cosh_convex : ConvexOn ℝ univ cosh := by
  refine convexOn_of_deriv2_nonneg convex_univ continuous_cosh.continuousOn
    differentiable_cosh.differentiableOn ?_ ?_
  · rw [Real.deriv_cosh]
    fun_prop
  · intro x _
    rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_cosh, Real.deriv_sinh]
    exact (cosh_pos x).le


theorem oval_convex (t : ℝ) : sphericalConvex (body oval strip t) := by
  apply project_convex
  rintro ⟨x, y⟩ ⟨hx, hxy⟩ ⟨u, v⟩ ⟨hu, huv⟩ a b ha hb hab
  change x ∈ strip at hx
  change u ∈ strip at hu
  change exp t * cosh y - cos x ≤ 0 at hxy
  change exp t * cosh v - cos u ≤ 0 at huv
  refine ⟨cos_concave.1 hx hu ha hb hab, ?_⟩
  have he := cos_concave.2 hx hu ha hb hab
  have hH := cosh_convex.2 (mem_univ y) (mem_univ v) ha hb hab
  simp only [smul_eq_mul] at he hH
  change exp t * cosh (a * y + b * v) - cos (a * x + b * u) ≤ 0
  linarith [mul_le_mul_of_nonneg_left hH (exp_pos t).le, mul_nonpos_of_nonneg_of_nonpos ha hxy,
    mul_nonpos_of_nonneg_of_nonpos hb huv]

theorem ellipse_convex (t : ℝ) : sphericalConvex (body ellipse univ t) := by
  apply project_convex
  rintro ⟨x, y⟩ ⟨_, hxy⟩ ⟨u, v⟩ ⟨_, huv⟩ a b ha hb hab
  change x ^ 2 / 4 + 4 * y ^ 2 - scale t ^ 3 ≤ 0 at hxy
  change u ^ 2 / 4 + 4 * v ^ 2 - scale t ^ 3 ≤ 0 at huv
  refine ⟨mem_univ _, ?_⟩
  have hh (z w : ℝ) : (a * z + b * w) ^ 2 ≤ a * z ^ 2 + b * w ^ 2 := by
    have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z - w))
    linear_combination (a * z ^ 2 + b * w ^ 2) * hab + h
  change (a * x + b * u) ^ 2 / 4 + 4 * (a * y + b * v) ^ 2 - scale t ^ 3 ≤ 0
  linear_combination a * hxy + b * huv + (scale t ^ 3) * hab + (hh x u) / 4 + 4 * hh y v


/-- Containment of the inverse gnomonic image in a plane section. -/
def IsRound (F : Level) (U : Set ℝ) (t : ℝ) : Prop :=
  ∃ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
    ∀ x ∈ U, ∀ y, F t x y = 0 →
      a * x + b * y + c = d * √(1 + (x ^ 2 + y ^ 2))

theorem plane_section {a b c d x y : ℝ} :
    (a * (gnomonic x y).1 + b * (gnomonic x y).2.1 + c * (gnomonic x y).2.2 = d)
      ↔ a * x + b * y + c = d * √(1 + (x ^ 2 + y ^ 2)) := by
  simp only [gnomonic]
  field_simp

private theorem axes_distinct {F : Level} {U : Set ℝ} {t u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (huU : u ∈ U) (huU' : -u ∈ U) (h0 : 0 ∈ U)
    (hp : F t u 0 = 0) (hn : F t (-u) 0 = 0)
    (hp' : F t 0 v = 0) (hn' : F t 0 (-v) = 0) : ¬ IsRound F U t := by
  rintro ⟨a, b, c, d, hnorm, h⟩
  have P := h _ huU _ hp
  have N := h _ huU' _ hn
  have P' := h _ h0 _ hp'
  have N' := h _ h0 _ hn'
  simp only [neg_sq, zero_pow (show 2 ≠ 0 by decide), add_zero, zero_add, mul_zero] at P N P' N'
  have ha : a = 0 := (mul_eq_zero.mp (show a * u = 0 by linarith)).resolve_right hu.ne'
  have hb : b = 0 := (mul_eq_zero.mp (show b * v = 0 by linarith)).resolve_right hv.ne'
  rw [ha, zero_mul, zero_add] at P
  rw [hb, zero_mul, zero_add] at P'
  have hd : d ≠ 0 := by
    intro he
    rw [he, zero_mul] at P
    simp [ha, hb, P] at hnorm
  have hs := mul_left_cancel₀ hd (P.symm.trans P')
  have hh := congrArg (fun z : ℝ => z ^ 2) hs
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)] at hh
  exact hne (by nlinarith)


private theorem cos_cosh_lt_one {x : ℝ} (hx : 0 < x) (hπ : x < π / 2) :
    cos x * cosh x < 1 := by
  let D := Icc (0 : ℝ) (π / 2)
  let g := fun u => -sin u * cosh u + cos u * sinh u
  have hg : StrictAntiOn g D := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold g; fun_prop) ?_
    intro z hz
    rw [interior_Icc] at hz
    have d := (((hasDerivAt_sin z).neg.fun_mul (hasDerivAt_cosh z)).fun_add
      ((hasDerivAt_cos z).fun_mul (hasDerivAt_sinh z))).deriv
    have hs := sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, pi_pos])
    have hn := sinh_pos_iff.mpr hz.1
    unfold g
    change deriv (fun u => (-sin) u * cosh u + cos u * sinh u) z < 0
    rw [d, Pi.neg_apply]
    linarith [mul_pos hs hn]
  have h0 : (0 : ℝ) ∈ D := ⟨le_rfl, by positivity⟩
  have hf : StrictAntiOn (fun u => cos u * cosh u) D := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) ?_
    intro z hz
    have hD := interior_subset hz
    rw [interior_Icc] at hz
    have h := hg h0 hD hz.1
    rw [((hasDerivAt_cos z).fun_mul (hasDerivAt_cosh z)).deriv]
    simpa [g] using h
  simpa using hf h0 (show x ∈ D from ⟨hx.le, hπ.le⟩) hx

theorem oval_nonround {t : ℝ} (ht : t < 0) : ¬ IsRound oval strip t := by
  let u := arccos (exp t)
  let v := arcosh (exp (-t))
  have he := exp_lt_one_iff.mpr ht
  have he' := one_lt_exp_iff.mpr (neg_pos.mpr ht)
  have hu : 0 < u := arccos_pos.mpr he
  have hv : 0 < v := arcosh_pos he'
  have huπ : u < π / 2 := arccos_lt_pi_div_two.mpr (exp_pos _)
  have hc : cos u = exp t := cos_arccos (by linarith [exp_pos t]) he.le
  have hH : cosh v = exp (-t) := cosh_arcosh he'.le
  have hne : u ≠ v := by
    intro heq
    have h := cos_cosh_lt_one hu huπ
    rw [hc, heq, hH, ← exp_add, add_neg_cancel, exp_zero] at h
    linarith
  apply axes_distinct hu hv hne
  · exact ⟨by linarith, huπ⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  all_goals simp [oval, hc, hH, ← exp_add]

theorem ellipse_nonround {t : ℝ} (ht : t < 0) : ¬ IsRound ellipse univ t := by
  let a := √(scale t ^ 3)
  have hs := scale_pos ht
  have ha : 0 < a := by unfold a; positivity
  have hs' : a ^ 2 = scale t ^ 3 := sq_sqrt (by positivity)
  apply axes_distinct (u := 2 * a) (v := a / 2) (by linarith) (by linarith)
    (by linarith) (mem_univ _) (mem_univ _) (mem_univ 0)
  all_goals unfold ellipse; rw [← hs']; ring


theorem oval_nested {s t : ℝ} (h : s ≤ t) : body oval strip t ⊆ body oval strip s := by
  rintro z ⟨hz, hp, hx, hF⟩
  refine ⟨hz, hp, hx, ?_⟩
  exact le_trans (sub_le_sub
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (cosh_pos (z.2.1 / z.2.2)).le) le_rfl) hF

theorem ellipse_nested {s t : ℝ} (h : s ≤ t) : body ellipse univ t ⊆ body ellipse univ s := by
  rintro z ⟨hz, hp, hx, hF⟩
  have he : scale t ≤ scale s := Real.sqrt_le_sqrt (by linarith)
  refine ⟨hz, hp, hx, ?_⟩
  exact le_trans (sub_le_sub_left (pow_le_pow_left₀ (sqrt_nonneg _) he 3) _) hF

def backward (F : Level) (U : Set ℝ) : Set Point := closure (⋃ t < (0 : ℝ), body F U t)

def lune : Set Point := {z | z ∈ sphere ∧ |z.1| ≤ π / 2 * z.2.2}

def hemisphere : Set Point := {z | z ∈ sphere ∧ 0 ≤ z.2.2}

theorem sphere_closed : IsClosed sphere := isClosed_eq (by fun_prop) continuous_const

private theorem perturb_north {S : Set Point} (z : Point)
    (hz : z ∈ sphere) (hp : 0 ≤ z.2.2)
    (h : ∀ r : ℝ, 0 < r → ∀ w ∈ sphere, 0 < w.2.2 →
        w.1 / w.2.2 = z.1 / (z.2.2 + r) → w ∈ S) : z ∈ closure S := by
  let L := fun r => √(z.1 ^ 2 + z.2.1 ^ 2 + (z.2.2 + r) ^ 2)
  let W := fun r => (z.1 / L r, z.2.1 / L r, (z.2.2 + r) / L r)
  change z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 = 1 at hz
  have hL : L 0 = 1 := by simp [L, hz]
  have hw : W 0 = z := by simp [W, hL]
  have hc : ContinuousAt W 0 := by unfold W; fun_prop (disch := simp [hL])
  have ht : Tendsto W (𝓝[>] 0) (𝓝 z) := by
    simpa only [hw] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hLr : 0 < L r := by unfold L; positivity
  apply h r hr
  · simp only [W, sphere, mem_ofPred_eq, div_pow]
    field_simp
    unfold L
    rw [sq_sqrt (by positivity)]
  · exact div_pos (by positivity) hLr
  · simp only [W]
    field_simp


theorem oval_limit : backward oval strip = lune := by
  refine Subset.antisymm (closure_minimal ?_ ?_) ?_
  · apply iUnion₂_subset
    rintro t _ z ⟨hz, hp, hx, _⟩
    refine ⟨hz, ?_⟩
    have hu : |z.1 / z.2.2| < π / 2 := abs_lt.mpr hx
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp] at hu
    exact hu.le
  · exact sphere_closed.inter (isClosed_le (f := fun z : Point => |z.1|) (g := fun z : Point => π / 2 * z.2.2)
      (by fun_prop) (by fun_prop))
  rintro z ⟨hz, hx⟩
  have hp : 0 ≤ z.2.2 := by
    exact nonneg_of_mul_nonneg_right ((abs_nonneg z.1).trans hx) (by positivity)
  apply perturb_north z hz hp
  intro r hr w hw hwp hq
  have hU : w.1 / w.2.2 ∈ strip := by
    apply abs_lt.mp
    rw [hq, abs_div, abs_of_pos (by positivity : 0 < z.2.2 + r), div_lt_iff₀ (by positivity)]
    linarith [mul_pos pi_pos hr]
  have hev := tendsto_exp_atBot.mul_const (cosh (w.2.1 / w.2.2))
  have hl := hev.eventually_lt_const (show 0 * cosh (w.2.1 / w.2.2) < cos (w.1 / w.2.2) by
    rw [zero_mul]; exact cos_pos_of_mem_Ioo hU)
  obtain ⟨t, hlt, ht⟩ := (hl.and (eventually_lt_atBot (0 : ℝ))).exists
  exact mem_iUnion₂.mpr ⟨t, ht, hw, hwp, hU, sub_nonpos.mpr hlt.le⟩

theorem ellipse_limit : backward ellipse univ = hemisphere := by
  refine Subset.antisymm (closure_minimal ?_ ?_) ?_
  · exact iUnion₂_subset fun _ _ _ h => ⟨h.1, h.2.1.le⟩
  · exact sphere_closed.inter (isClosed_le (f := fun _ : Point => (0 : ℝ)) (g := fun z : Point => z.2.2)
      continuous_const (by fun_prop))
  rintro z ⟨hz, hp⟩
  apply perturb_north z hz hp
  intro r hr w hw hwp _
  let a := (w.1 / w.2.2) ^ 2 / 4 + 4 * (w.2.1 / w.2.2) ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  let t := -(3 / 4) * (a + 1) ^ 2
  have ht : t < 0 := by unfold t; exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  have he : scale t = a + 1 := by
    unfold scale
    rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by positivity)]
    unfold t
    ring
  refine mem_iUnion₂.mpr ⟨t, ht, hw, hwp, mem_univ _, ?_⟩
  change a - scale t ^ 3 ≤ 0
  rw [he]
  nlinarith [pow_nonneg ha 3]


/-- The boundary heights of all the projected ellipses tend uniformly to zero. -/
theorem ellipse_equator (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atBot, ∀ x y, ellipse t x y = 0 →
      0 < (gnomonic x y).2.2 ∧ (gnomonic x y).2.2 < ε := by
  have ht : Tendsto scale atBot atTop := by
    have H := tendsto_neg_atBot_atTop.const_mul_atTop (show (0 : ℝ) < 4 / 3 by norm_num)
    exact tendsto_sqrt_atTop.comp (show Tendsto (fun t : ℝ => -4 * t / 3) atBot atTop by
      convert! H using 1; ext; ring)
  have he := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht
  filter_upwards [he.eventually_gt_atTop (4 * (1 / ε) ^ 2)] with t h
  intro x y heq
  change _ < scale t ^ 3 at h
  unfold ellipse at heq
  have hlt : 1 / ε < √(1 + (x ^ 2 + y ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / ε)]
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith [sq_nonneg x]
  simp only [gnomonic]
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hlt)⟩

end AncientSphere.Examples

