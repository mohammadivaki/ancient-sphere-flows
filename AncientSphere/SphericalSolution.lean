module

public import AncientSphere.Shape
public import AncientSphere.Graph

/-!
# The strictly convex spherical solution in Section 3

The sphere is parametrized by the unit directions at its pole. Its
Weingarten operator is multiplication by the cotangent of its radius.
Integrating the radial equation fixes the maximal interval uniquely once
the collapse time is prescribed.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

namespace Round

variable {F R : ℝ → ℝ} {J : Set ℝ}

/-- The radius of every strictly convex spherical solution collapsing at
time zero agrees with the inverse of the time integral. In particular,
its time interval is contained in the one used in Definition 3.3. -/
theorem Speed.maximal (h : Speed F) (hJ : J ⊆ Iio 0)
    (hi : ∀ t ∈ J, Ico t 0 ⊆ J)
    (hr : ∀ t ∈ J, R t ∈ Ioo (0:ℝ) (π/2))
    (hd : ∀ t ∈ J, HasDerivAt R (-F (cot (R t))) t)
    (hc : Tendsto R (𝓝[<] 0) (𝓝 0)) :
    J ⊆ times F ∧ EqOn R (radius F) J := by
  let f := fun t => clock F (R t) + t
  have he (t : ℝ) (ht : t ∈ J) : -clock F (R t) = t := by
    have h0 := show t < 0 from hJ ht
    have d (u : ℝ) (hu : u ∈ J) : HasDerivAt f 0 u := by
      have hh := ((h.clock_deriv (hr u hu)).comp u (hd u hu)).add (hasDerivAt_id' u)
      rw [mul_neg,inv_mul_cancel₀ (h.pos (cot_pos (hr u hu))).ne',neg_add_cancel] at hh
      exact hh
    have heq : ∀ᶠ u in 𝓝[<] (0:ℝ), f t = f u := by
      filter_upwards [Ioo_mem_nhdsLT h0] with u hu
      have hd' (y) (hy : y ∈ Icc t u) := d y (hi t ht ⟨hy.1,hy.2.trans_lt hu.2⟩)
      obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hu.1
        (fun y hy => (hd' y hy).continuousAt.continuousWithinAt)
        (fun y hy => hd' y ⟨hy.1.le,hy.2.le⟩)
      apply Eq.symm
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz'.symm).resolve_right (sub_pos.mpr hu.1).ne')
    have hnear : Tendsto R (𝓝[<] 0) (𝓝[Icc 0 (R t)] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩
      filter_upwards [Ioo_mem_nhdsLT h0,hc.eventually (gt_mem_nhds (hr t ht).1)] with u hu hu'
      exact ⟨(hr u (hi t ht ⟨hu.1.le,hu.2⟩)).1.le,hu'.le⟩
    have hl := ((h.clock_cont (hr t ht) 0 ⟨le_rfl,(hr t ht).1.le⟩).tendsto.comp hnear).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ)) (a := 0)))
    have hlim : Tendsto f (𝓝[<] 0) (𝓝 0) := by simpa [f,Function.comp_def] using hl
    have hh := tendsto_nhds_unique (tendsto_const_nhds.congr' heq) hlim
    unfold f at hh
    linarith
  constructor
  · intro t ht
    exact he t ht ▸ h.clock_mem (hr t ht)
  · intro t ht
    exact ((h.radius_clock (hr t ht)).symm.trans (congrArg (radius F) (he t ht)))

/-- In the infinite-lifetime case the backward limit is still an equator. -/
theorem Speed.equator_ancient (h : Speed F) (hJ : times F = Iio 0) :
    Tendsto (radius F) atBot (𝓝 (π/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt ha (show (0:ℝ) < π/2 by positivity))
    have hr₀ : r ∈ Ioo (0:ℝ) (π/2) := ⟨(le_max_right _ _).trans_lt hr,hr'⟩
    filter_upwards [eventually_lt_atBot (-clock F r)] with t ht
    have ht' : t ∈ times F := hJ.symm ▸ (show t ∈ Iio 0 from ht.trans (h.clock_mem hr₀).1)
    have hh := h.radius_anti ht' (h.clock_mem hr₀) ht
    rw [h.radius_clock hr₀] at hh
    exact ((le_max_left _ _).trans_lt hr).trans hh
  · intro b hb
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    exact (h.radius_spec (show t ∈ times F by rwa [hJ])).1.2.trans hb

end Round

variable {n : ℕ} {F f : (Fin n → ℝ) → ℝ} {p : ℝ}

/-- Restriction of a one-homogeneous curvature function to a round slice. -/
theorem diagonal_homogeneous
    (hh : ∀ k : Fin n → ℝ, (∀ i, 0 < k i) → ∀ r : ℝ, 0 < r → f (r • k) = r * f k)
    (r : ℝ) (hr : 0 < r) : diag f r = f 1 * r := by
  rw [mul_comm,← hh 1 (fun _ => one_pos) r hr]
  simp [diag,Pi.smul_def]

/-- Lemma 3.1(i). The calculation on the diagonal only needs strict
increase and homogeneity of f. In the paper f(1,…,1) is normalized to n. -/
theorem lemma_3_1_i [NeZero n] (hF : Speed F) (hp : p ∈ Ioo (0:ℝ) 1)
    (hf : StrictMonoOn f {k | ∀ i, 0 < k i})
    (hh : ∀ k : Fin n → ℝ, (∀ i, 0 < k i) → ∀ r : ℝ, 0 < r → f (r • k) = r * f k)
    (he : ∀ k : Fin n → ℝ, (∀ i, 0 < k i) → F k = f k ^ p) :
    ∃ T : ℝ, 0 < T ∧ Round.times (diag F) = Ioo (-T) 0 ∧
      Tendsto (Round.radius (diag F)) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (Round.radius (diag F)) (𝓝[>] (-T)) (𝓝 (π / 2)) := by
  have hpos : 0 < f 1 := by
    have hlt : (1 : Fin n → ℝ) < (fun _ => 2) := by
      exact lt_of_le_not_ge (fun _ => one_le_two) (fun h => (by norm_num : ¬ (2:ℝ) ≤ 1) (h 0))
    have hh' : f 1 < diag f 2 := hf (fun _ => one_pos) (fun _ => by norm_num) hlt
    rw [diagonal_homogeneous hh _ (by norm_num)] at hh'
    linarith
  apply hF.on_diagonal.sublinear_power hpos hp.1 hp.2
  intro r hr
  rw [← diagonal_homogeneous hh r hr]
  exact he _ (fun _ => hr)

/-- Lemma 3.1(ii). Integration of the radial equation gives the ancient
interval and the explicit solution for an arbitrary normalization. -/
theorem lemma_3_1_ii (hF : Speed F)
    (hh : ∀ k : Fin n → ℝ, (∀ i, 0 < k i) → ∀ r : ℝ, 0 < r → F (r • k) = r * F k) :
    Round.times (diag F) = Iio 0 ∧
      (∀ t < 0, cos (Round.radius (diag F) t) = exp (F 1 * t)) ∧
      Tendsto (Round.radius (diag F)) atBot (𝓝 (π/2)) := by
  have he := hF.on_diagonal.one_homogeneous (diagonal_homogeneous hh)
  exact ⟨he,fun t ht => hF.on_diagonal.cos_radius (diagonal_homogeneous hh)
    (show t ∈ Round.times (diag F) by rwa [he]),hF.on_diagonal.equator_ancient he⟩


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every orthonormal pair consisting of a position and a normal admits
an orthonormal frame of the tangent plane. -/
theorem TangentFrame.exists [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n+2)
    {q m : E} (hq : ‖q‖ = 1) (hm : ‖m‖ = 1) (ho : ⟪q,m⟫ = 0) :
    ∃ U : Fin n → E, TangentFrame q m U := by
  let W : Fin 2 → E := ![q,m]
  have hw : Orthonormal ℝ W := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have ho' : ⟪m,q⟫ = 0 := (real_inner_comm _ _).trans ho
    fin_cases i <;> fin_cases j <;> simp [W,hq,hm,ho,ho']
  let S := Submodule.span ℝ (range W)
  have he : Module.finrank ℝ S = 2 := (finrank_span_eq_card hw.linearIndependent).trans
    (Fintype.card_fin 2)
  have ht : Module.finrank ℝ Sᗮ = n := by
    have := S.finrank_add_finrank_orthogonal
    omega
  let B := (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr ht)
  have hq' : q ∈ S := Submodule.subset_span (mem_range_self (f := W) 0)
  have hm' : m ∈ S := Submodule.subset_span (mem_range_self (f := W) 1)
  refine ⟨fun i => (B i : E), B.orthonormal.comp_linearIsometry Sᗮ.subtypeₗᵢ,
    fun i => Submodule.inner_right_of_mem_orthogonal hq' (B i).property,
    fun i => Submodule.inner_right_of_mem_orthogonal hm' (B i).property,?_⟩
  intro v hv hv'
  have hv₀ : v ∈ Sᗮ := by
    apply (S.mem_orthogonal _).mpr
    intro y hy
    refine Submodule.span_induction (p := fun y _ => ⟪y,v⟫ = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i,rfl⟩
      fin_cases i <;> simp [W,hv,hv']
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left,ha,hb,add_zero]
    · intro c a _ ha; rw [real_inner_smul_left,ha,mul_zero]
  have heq := congrArg (fun z : Sᗮ => (z : E)) (B.sum_repr ⟨v,hv₀⟩).symm
  simp only [Submodule.coe_sum,Submodule.coe_smul,OrthonormalBasis.repr_apply_apply] at heq
  exact heq.trans (Finset.sum_congr rfl fun i _ =>
    congrArg (· • (B i : E)) (real_inner_comm v (B i : E)))

namespace Round

variable {e : E} {r : ℝ} {x : equator e}

def point (e : E) (r : ℝ) (x : equator e) := cos r • e + sin r • (x : E)

def inward (e : E) (r : ℝ) (x : equator e) := sin r • e - cos r • (x : E)

theorem position_unit (he : ‖e‖ = 1) (r : ℝ) (x : equator e) : ‖point e r x‖ = 1 := by
  have hh : ‖point e r x‖ ^ 2 = 1 := by
    rw [point,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (x : E) e,x.property.2,norm_smul,norm_smul,he,x.property.1,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
    linarith [sin_sq_add_cos_sq r]
  nlinarith [norm_nonneg (point e r x)]

theorem normal_unit (he : ‖e‖ = 1) (r : ℝ) (x : equator e) : ‖inward e r x‖ = 1 := by
  have hh : ‖inward e r x‖ ^ 2 = 1 := by
    rw [inward,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (x : E) e,x.property.2,norm_smul,norm_smul,he,x.property.1,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
    linarith [sin_sq_add_cos_sq r]
  nlinarith [norm_nonneg (inward e r x)]

theorem orthogonal (he : ‖e‖ = 1) (r : ℝ) (x : equator e) :
    ⟪point e r x,inward e r x⟫ = 0 := by
  simp only [point,inward,inner_sub_right,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm (x:E) e,x.property.2,
    inner_self_one he,inner_self_one x.property.1]
  ring

theorem image (he : ‖e‖ = 1) (hr : r ∈ Ioo (0:ℝ) (π/2)) :
    range (point e r) = {y : E | ‖y‖ = 1 ∧ ⟪y,e⟫ = cos r} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨position_unit he r x,by simp [point,inner_add_left,real_inner_smul_left,he,x.property.2]⟩
  rintro ⟨hy,hye⟩
  have hs := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,pi_pos])
  let a := (sin r)⁻¹ • (y - cos r • e)
  have hn : ‖y - cos r • e‖ = sin r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hy,he,mul_one,Real.norm_eq_abs,
      sq_abs,hye]
    linarith [sin_sq_add_cos_sq r]
  have ha : a ∈ equator e := by
    constructor
    · unfold a
      rw [norm_smul,hn,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hs.ne']
    · simp [a,inner_sub_left,real_inner_smul_left,hye,he]
  refine ⟨⟨a,ha⟩,?_⟩
  change cos r • e + sin r • ((sin r)⁻¹ • (y - cos r • e)) = y
  rw [smul_inv_smul₀ hs.ne']
  abel

theorem motion (hF : AncientSphere.Speed F) {t : ℝ} (ht : t ∈ times (diag F)) (x : equator e) :
    HasDerivAt (fun s => point e (radius (diag F) s) x)
      (F (fun _ => cot (radius (diag F) t)) • inward e (radius (diag F) t) x) t := by
  have hd := hF.on_diagonal.radius_deriv ht
  refine ((hd.cos.smul_const e).add (hd.sin.smul_const (x : E))).congr_deriv ?_
  unfold inward diag
  module


lemma tangent_to_pole {v : E} (hp : ⟪point e r x,v⟫ = 0)
    (hn : ⟪inward e r x,v⟫ = 0) : ⟪e,v⟫ = 0 ∧ ⟪(x:E),v⟫ = 0 := by
  simp only [point,inward,inner_add_left,inner_sub_left,real_inner_smul_left] at hp hn
  constructor
  · linear_combination cos r * hp + sin r * hn - ⟪e,v⟫ * sin_sq_add_cos_sq r
  · linear_combination sin r * hp - cos r * hn - ⟪(x:E),v⟫ * sin_sq_add_cos_sq r

def lift (e : E) (r : ℝ) : Set (E × E) := range (fun x => (point e r x,inward e r x))

/-- The geodesic in the sphere of radius r corresponding to a great circle
of the angular sphere. Differentiating the inward normal gives the shape
operator cot r times the identity. -/
theorem round_curve (hr : r ∈ Ioo (0:ℝ) (π/2))
    {U : Fin n → E} (hU : TangentFrame (point e r x) (inward e r x) U)
    (v : E) (hp : ⟪point e r x,v⟫ = 0) (hn : ⟪inward e r x,v⟫ = 0) :
    ∃ γ ν V : ℝ → E, PrincipalCurve (lift e r) (point e r x) (inward e r x) U
      (fun _ => cot r) v γ ν V := by
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ => point e r x,fun _ => inward e r x,fun _ => 0,rfl,rfl,rfl,
      Eventually.of_forall fun s =>
      ⟨⟨x,rfl⟩,hasDerivAt_const _ _,inner_zero_right _,inner_zero_right _⟩,
      differentiableAt_const _,differentiableAt_const _,?_,?_⟩ <;> simp
  have hs := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,pi_pos])
  have Hv := norm_pos_iff.mpr hv
  obtain ⟨hev,hxv⟩ := tangent_to_pole hp hn
  let a := ‖v‖⁻¹ • v
  have ha : Graph.direction e x a := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [a,norm_smul,inv_mul_cancel₀ Hv.ne']
    · unfold a
      rw [real_inner_comm,real_inner_smul_right,hev,mul_zero]
    · unfold a
      rw [real_inner_smul_right,hxv,mul_zero]
  let c := ‖v‖ / sin r
  let w := fun s => Graph.arc (x:E) a (s*c)
  let W := fun s => (-sin (s*c) * c) • (x:E) + (cos (s*c)*c) • a
  have hmem (s) : w s ∈ equator e := Graph.arc_mem x.property ha _
  have hw (s) : HasDerivAt w (W s) s := by
    have d := (hasDerivAt_id' s).mul_const c
    simpa [w,W,Graph.arc,mul_comm] using! (d.cos.smul_const (x:E)).add (d.sin.smul_const a)
  have hw' : HasDerivAt W ((-c^2) • (x:E)) 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).mul_const c
    have h := (((d.sin.neg).mul_const c).smul_const (x:E)).add
      ((d.cos.mul_const c).smul_const a)
    simpa [W,pow_two] using! h
  have hew (s) : ⟪e,W s⟫ = 0 := by
    unfold W
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (x:E) e,x.property.2,real_inner_comm a e,ha.1.2]
    ring
  have hww (s) : ⟪w s,W s⟫ = 0 := by
    have hh := ((hw s).inner ℝ (hw s)).unique ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => inner_self_one (hmem u).1))
    rw [real_inner_comm (w s) (W s)] at hh
    linarith
  let γ := fun s => cos r • e + sin r • w s
  let ν := fun s => sin r • e - cos r • w s
  let V := fun s => sin r • W s
  have hzero : w 0 = x := by simp [w]
  have hvel : V 0 = v := by
    simp only [V,W,zero_mul,sin_zero,neg_zero,zero_smul,zero_add,cos_zero,one_mul,
      c,a,smul_smul]
    rw [show sin r * (‖v‖ / sin r * ‖v‖⁻¹) = 1 by field_simp,one_smul]
  have dn : HasDerivAt ν (-(cos r • W 0)) 0 := by
    simpa [ν] using! (hasDerivAt_const 0 (sin r • e)).sub ((hw 0).const_smul (cos r))
  have dv : HasDerivAt V (sin r • ((-c^2) • (x:E))) 0 := hw'.const_smul _
  refine ⟨γ,ν,V,by simp [γ,hzero,point],by simp [ν,hzero,inward],hvel,?_,
    dn.differentiableAt,dv.differentiableAt,?_,?_⟩
  · refine Eventually.of_forall fun s => ⟨⟨⟨w s,hmem s⟩,rfl⟩,
      ((hw s).const_smul (sin r)).const_add _,?_,?_⟩ <;>
      simp [γ,ν,V,inner_add_left,inner_sub_left,real_inner_smul_left,
        real_inner_smul_right,hew,hww]
  · intro i
    have hh := (tangent_to_pole (hU.radial i) (hU.normal i)).2
    rw [dv.deriv,real_inner_smul_left,real_inner_smul_left,hh,mul_zero,mul_zero]
  · intro i
    rw [dn.deriv,← hvel]
    unfold V
    rw [inner_neg_left,real_inner_smul_left,real_inner_smul_left,
      cot_eq_cos_div_sin]
    field_simp

theorem tangents [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n+2)
    (he : ‖e‖ = 1) (hF : AncientSphere.Speed F) :
    TangentMap (times (diag F)) (fun t => lift e (radius (diag F) t))
      (fun t => point e (radius (diag F) t)) (fun t => inward e (radius (diag F) t))
      (fun t _ _ => cot (radius (diag F) t) : ℝ → equator e → Fin n → ℝ) := by
  intro t ht x
  obtain ⟨U,hU⟩ := TangentFrame.exists hd (position_unit he (radius (diag F) t) x)
    (normal_unit he _ _) (orthogonal he _ _)
  exact ⟨U,hU,round_curve (hF.on_diagonal.radius_spec ht).1 hU⟩

/-- The comparison spheres are actual solutions of (1.1), with the
principal curvatures computed from the inward normal. -/
theorem spherical_solution [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = n+2)
    (he : ‖e‖ = 1) (hF : AncientSphere.Speed F) :
    OuterGeometry F (fun t => lift e (radius (diag F) t))
      (fun t => point e (radius (diag F) t)) (fun t => inward e (radius (diag F) t))
      (fun t _ _ => cot (radius (diag F) t)) := by
  apply (tangents hd he hF).outerGeometry hF _ (fun _ _ => rfl)
    (fun _ _ => position_unit he _) (fun _ _ => normal_unit he _)
    (fun _ _ => orthogonal he _) (fun _ ht _ _ => (cot_pos (hF.on_diagonal.radius_spec ht).1).le)
    (fun _ ht => motion hF ht)
  have hc : ContinuousOn (fun p : ℝ × equator e => radius (diag F) p.1)
      (times (diag F) ×ˢ univ) :=
    fun p hp => ((hF.on_diagonal.radius_cont hp.1).comp continuous_fst.continuousAt).continuousWithinAt
  exact ((Real.continuous_cos.comp_continuousOn hc).smul continuousOn_const).add
    ((Real.continuous_sin.comp_continuousOn hc).smul (continuous_subtypeVal.comp continuous_snd).continuousOn)

/-- The angular parametrization is injective for every positive radius. -/
theorem point_injective (e : E) (hr : r ∈ Ioo (0:ℝ) (π/2)) :
    Function.Injective (point e r) := by
  intro x y heq
  have hs := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,pi_pos])
  unfold point at heq
  apply Subtype.ext
  exact smul_right_injective E hs.ne' (add_left_cancel heq)

/-- The formula for the limiting radii gives pointwise convergence to
the pole and to the equator in the ambient space. -/
theorem point_limits {R : ℝ → ℝ} {l : Filter ℝ} (h₀ : Tendsto R (𝓝[<] 0) (𝓝 0))
    (h₁ : Tendsto R l (𝓝 (π/2))) (x : equator e) :
    Tendsto (fun t => point e (R t) x) (𝓝[<] 0) (𝓝 e) ∧
    Tendsto (fun t => point e (R t) x) l (𝓝 (x:E)) := by
  have hc : Continuous (fun r => point e r x) := by unfold point; fun_prop
  constructor
  · simpa [Function.comp_def,point] using (hc.tendsto 0).comp h₀
  · simpa [Function.comp_def,point] using (hc.tendsto (π/2)).comp h₁

end Round
end AncientSphere

