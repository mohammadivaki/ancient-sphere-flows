module

public import AncientSphere.SphericalSolution
public import AncientSphere.GeodesicSphere

/-!
# The maximal family of geodesic spheres as an embedded solution

The cone over the closed ball of radius r about e is described by a single
inequality. Its inward normals give the corresponding supporting hemispheres.
The defining function in space-time is normalized to have the prescribed
spatial derivative in the ambient space.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Round

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {r t : ℝ} {n : ℕ} {F : (Fin n → ℝ) → ℝ}

def cap (e : E) (r : ℝ) : Set E := {z | cos r * ‖z‖ ≤ ⟪z,e⟫}

lemma positive_sine (hr : r ∈ Ioo (0:ℝ) (π/2)) : 0 < sin r :=
  sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,pi_pos])

lemma positive_cosine (hr : r ∈ Ioo (0:ℝ) (π/2)) : 0 < cos r :=
  cos_pos_of_mem_Ioo ⟨by linarith [hr.1,pi_pos],hr.2⟩

lemma scaled_inward (e : E) (r : ℝ) (x : equator e) :
    sin r • inward e r x = e - cos r • point e r x := by
  unfold inward point
  rw [smul_sub,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    ← sq,← sq,show sin r ^ 2 = 1 - cos r ^ 2 by linarith [sin_sq_add_cos_sq r]]
  module

lemma support (he : ‖e‖ = 1) (hr : r ∈ Ioo (0:ℝ) (π/2)) (x : equator e) :
    inward e r x ∈ polar (cap e r) := by
  refine ⟨normal_unit he r x,?_⟩
  intro z hz
  have hh : ⟪z,point e r x⟫ ≤ ‖z‖ := by
    simpa [position_unit he r x] using
      (le_abs_self _).trans (abs_real_inner_le_norm z (point e r x))
  apply nonneg_of_mul_nonneg_right _ (positive_sine hr)
  rw [← real_inner_smul_right,scaled_inward,inner_sub_right,real_inner_smul_right]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hh (positive_cosine hr).le).trans hz)

lemma cap_hull (he : ‖e‖ = 1) (hr : r ∈ Ioo (0:ℝ) (π/2)) [Nonempty (equator e)]
    (z : E) (hz : ∀ x : equator e, 0 ≤ ⟪z,inward e r x⟫) : z ∈ cap e r := by
  let v := z - ⟪z,e⟫ • e
  have hv : ⟪v,e⟫ = 0 := by simp [v,inner_sub_left,real_inner_smul_left,he]
  have hnorm : ‖v‖ ^ 2 = ‖z‖ ^ 2 - ⟪z,e⟫ ^ 2 := by
    rw [show v = z - ⟪z,e⟫ • e from rfl,norm_sub_sq_real,real_inner_smul_right,
      norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  obtain ⟨x,hx⟩ : ∃ x : equator e, ⟪z,(x:E)⟫ = ‖v‖ := by
    have hu (x : equator e) : ⟪z,(x:E)⟫ = ⟪v,(x:E)⟫ := by
      unfold v
      rw [inner_sub_left,real_inner_smul_left,real_inner_comm (x:E) e,x.property.2,
        mul_zero,sub_zero]
    by_cases h : v = 0
    · obtain ⟨x⟩ := ‹Nonempty (equator e)›
      exact ⟨x,by rw [hu,h,inner_zero_left,norm_zero]⟩
    have hp := norm_pos_iff.mpr h
    let x : equator e := ⟨‖v‖⁻¹ • v, by simp [norm_smul,inv_mul_cancel₀ hp.ne'],
      by rw [real_inner_smul_left,hv,mul_zero]⟩
    refine ⟨x,?_⟩
    rw [hu]
    change ⟪v,‖v‖⁻¹ • v⟫ = _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hh := hz x
  rw [inward,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hx] at hh
  have hc := positive_cosine hr
  have hs := positive_sine hr
  have hz₀ : 0 ≤ ⟪z,e⟫ :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hc.le (norm_nonneg v)).trans (sub_nonneg.mp hh)) hs
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (sub_nonneg.mp hh) 2
  rw [mul_pow,mul_pow,hnorm] at hsq
  apply (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg z)) hz₀).mp
  rw [mul_pow]
  linarith only [hsq,congrArg (· * ⟪z,e⟫ ^ 2) (sin_sq_add_cos_sq r)]

theorem cap_body (he : ‖e‖ = 1) (hr : r ∈ Ioo (0:ℝ) (π/2)) [Nonempty (equator e)] :
    Body (cap e r) (lift e r) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    change cos r * ‖point e r x‖ ≤ ⟪point e r x,e⟫
    rw [position_unit he,point,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,x.property.2,inner_self_one he]
    simp
  · rintro _ ⟨x,rfl⟩
    exact support he hr x
  · exact fun z hz => cap_hull he hr z (fun x => hz _ ⟨x,rfl⟩)
  · exact ⟨e,he,fun z hz => (mul_nonneg (positive_cosine hr).le (norm_nonneg z)).trans hz⟩
  · refine ⟨e,he,sin r,positive_sine hr,?_⟩
    intro m hm
    have hi : e - sin r • m ∈ cap e r := by
      apply cap_hull he hr
      intro x
      have hh := le_one_inner hm.1 (normal_unit he r x)
      have hh' : ⟪e,inward e r x⟫ = sin r := by
        rw [inward,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
          inner_self_one he,real_inner_comm (x:E) e,x.property.2]
        ring
      rw [inner_sub_left,real_inner_smul_left,hh']
      exact sub_nonneg.mpr (mul_le_of_le_one_right (positive_sine hr).le hh)
    have hh := hm.2 _ hi
    rw [inner_sub_left,real_inner_smul_left,inner_self_one hm.1,mul_one] at hh
    exact sub_nonneg.mp hh

theorem cap_covers (he : ‖e‖ = 1) (hr : r ∈ Ioo (0:ℝ) (π/2)) :
    Covers (cap e r) (lift e r) := by
  rintro z hz hu ⟨m,hm,hz'⟩
  have heq : ⟪z,e⟫ = cos r := by
    change cos r * ‖z‖ ≤ ⟪z,e⟫ at hz
    rcases hz.eq_or_lt with heq|hlt
    · simpa only [hu,mul_one] using heq.symm
    have hi : z ∈ interior (cap e r) := by
      apply mem_interior_iff_mem_nhds.mpr
      exact mem_of_superset ((isOpen_lt (continuous_const.mul continuous_norm)
        (continuous_id.inner continuous_const)).mem_nhds hlt) (fun _ hy => le_of_lt hy)
    exact ((interior_polar_positive hi hm).ne' hz').elim
  obtain ⟨x,hx⟩ := (show z ∈ range (point e r) by rw [image he hr]; exact ⟨hu,heq⟩)
  exact ⟨_,⟨x,rfl⟩,hx⟩


/-- Smoothness in the open interval follows by repeatedly differentiating
the radial equation. -/
theorem smooth_radius (hF : AncientSphere.Speed F) :
    ContDiffOn ℝ ∞ (radius (diag F)) (times (diag F)) := by
  let R := radius (diag F)
  have hd : DifferentiableOn ℝ R (times (diag F)) :=
    fun t ht => (hF.on_diagonal.radius_deriv ht).differentiableAt.differentiableWithinAt
  have hr := fun t (ht : t ∈ times (diag F)) => (hF.on_diagonal.radius_spec ht).1
  apply contDiffOn_infty.mpr
  intro m
  induction m with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen (times_open _)]
    refine ⟨hd,by simp,?_⟩
    have hc : ContDiffOn ℝ m (fun t => fun _ : Fin n => cot (R t)) (times (diag F)) := by
      apply contDiffOn_pi.mpr
      intro i
      exact (ih.cos.div ih.sin (fun _ ht => (positive_sine (hr _ ht)).ne')).congr
        (fun t _ => cot_eq_cos_div_sin _)
    have hF' := (hF.smooth.of_le (show (m : WithTop ℕ∞) ≤ ∞ by simp)).comp hc
      (fun t ht _ => cot_pos (hr t ht))
    exact hF'.neg.congr fun t ht => (hF.on_diagonal.radius_deriv ht).deriv

/-- On the unit sphere the defining equation is the latitude equation.
A multiple of the equation of the unit sphere removes the radial
component of the spatial derivative. -/
theorem defining (he : ‖e‖ = 1) (hF : AncientSphere.Speed F) (ht : t ∈ times (diag F))
    (x : equator e) :
    DefinedAt (fun s => point e (radius (diag F) s))
      (fun s => inward e (radius (diag F) s)) t x := by
  let R := radius (diag F)
  let r := R t
  let P := point e r x
  let D := fun z : ℝ × E =>
    (⟪z.2,e⟫ - cos (R z.1) - cos r / 2 * (⟪z.2,z.2⟫ - 1)) / sin r
  have hs : 0 < sin r := positive_sine (hF.on_diagonal.radius_spec ht).1
  have hR : ContDiffAt ℝ ∞ R t :=
    (smooth_radius hF).contDiffAt ((times_open _).mem_nhds ht)
  have hd : ContDiffAt ℝ ∞ D (t,P) := by
    have hh : ContDiffAt ℝ ∞ (fun z : ℝ × E => R z.1) (t,P) :=
      hR.comp (f := @Prod.fst ℝ E) (t,P) contDiffAt_fst
    unfold D
    exact (((contDiffAt_snd.inner ℝ contDiffAt_const).sub hh.cos).sub
      (contDiffAt_const.mul ((contDiffAt_snd.inner ℝ contDiffAt_snd).sub contDiffAt_const))).div
      contDiffAt_const hs.ne'
  refine ⟨D,hd,?_,?_⟩
  · have hn : ∀ᶠ z : ℝ × E in 𝓝 (t,P), z.1 ∈ times (diag F) :=
      continuous_fst.continuousAt.eventually ((times_open _).eventually_mem ht)
    filter_upwards [hn] with z hz
    intro hy
    rw [image he (hF.on_diagonal.radius_spec hz).1]
    simp [D,hy,div_eq_zero_iff,hs.ne',sub_eq_zero,R]
  · intro v
    let l := fun s : ℝ => (t,P + s • v)
    have hp : HasDerivAt (fun s : ℝ => P + s • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add P
    have hl : HasDerivAt l (0,v) 0 := (hasDerivAt_const _ t).prodMk hp
    have h0 : l 0 = (t,P) := by simp [l]
    have h' := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
    have hh := ((((hp.inner ℝ (hasDerivAt_const 0 e)).sub_const (cos (R t))).sub
      (((hp.inner ℝ hp).sub_const 1).const_mul (cos r / 2))).div_const (sin r))
    change fderiv ℝ D (t,P) (0,v) = ⟪v,inward e r x⟫
    rw [h'.unique hh,zero_smul,add_zero,inner_zero_right,zero_add,real_inner_comm v P]
    rw [div_eq_iff hs.ne',mul_comm _ (sin r),← real_inner_smul_right,scaled_inward,
      inner_sub_right,real_inner_smul_right]
    unfold P
    ring


def curvatures (F : (Fin n → ℝ) → ℝ) (e : E) (t : ℝ) (_ : equator e) (_ : Fin n) :=
  cot (radius (diag F) t)

theorem strict (e : E) (hF : AncientSphere.Speed F) (ht : t ∈ times (diag F))
    (x : equator e) (i : Fin n) : 0 < curvatures F e t x i :=
  cot_pos (hF.on_diagonal.radius_spec ht).1

theorem regular (e : E) (hF : AncientSphere.Speed F) : Regular F (curvatures F e) :=
  Or.inl fun _ ht => strict e hF ht

theorem bounded_past (e : E) (hF : AncientSphere.Speed F) : BoundedPast F (curvatures F e) := by
  obtain ⟨r,hr⟩ := nonempty_Ioo.mpr (show (0:ℝ) < π/2 by positivity)
  have ht₀ := hF.on_diagonal.clock_mem hr
  refine ⟨_,ht₀,∑ _ : Fin n, cot r,?_⟩
  intro t ht ht' x
  have hh := hF.on_diagonal.radius_anti.antitoneOn ht ht₀ ht'
  rw [hF.on_diagonal.radius_clock hr] at hh
  exact Finset.sum_le_sum fun _ _ => cot_anti hr (hF.on_diagonal.radius_spec ht).1 hh

theorem embedded [FiniteDimensional ℝ E] [NeZero n] (hd : Module.finrank ℝ E = n+2)
    (he : ‖e‖ = 1) (hF : AncientSphere.Speed F) :
    Embedded F (fun t => cap e (radius (diag F) t)) (fun t => lift e (radius (diag F) t))
      (fun t => point e (radius (diag F) t)) (fun t => inward e (radius (diag F) t))
      (curvatures F e) := by
  obtain ⟨x,hx⟩ := exists_equator (by have := NeZero.pos n; omega : 3 ≤ Module.finrank ℝ E) e
  let : Nonempty (equator e) := ⟨⟨x,hx⟩⟩
  have h := spherical_solution hd he hF
  have hc : ContinuousOn (fun p : ℝ × equator e => radius (diag F) p.1)
      (times (diag F) ×ˢ univ) :=
    fun p hp => ((hF.on_diagonal.radius_cont hp.1).comp continuous_fst.continuousAt).continuousWithinAt
  have hr := fun t (ht : t ∈ times (diag F)) => (hF.on_diagonal.radius_spec ht).1
  refine ⟨⟨h.cont,?_,?_,h.point,h.normal,h.orth,h.image,
    fun _ ht => cap_body he (hr _ ht),fun _ ht => cap_covers he (hr _ ht),
    h.nonneg,tangents hd he hF,h.motion⟩,
    fun _ ht => point_injective e (hr _ ht),fun _ ht => defining he hF ht,
    fun _ _ _ _ _ _ => le_rfl,?_⟩
  · exact ((Real.continuous_sin.comp_continuousOn hc).smul continuousOn_const).sub
      ((Real.continuous_cos.comp_continuousOn hc).smul
        (continuous_subtypeVal.comp continuous_snd).continuousOn)
  · intro t ht y
    have d := hF.on_diagonal.radius_deriv ht
    exact ((d.sin.smul_const e).sub (d.cos.smul_const (y:E))).differentiableAt
  · apply continuousOn_pi.mpr
    intro i
    exact ((Real.continuous_cos.comp_continuousOn hc).div
      (Real.continuous_sin.comp_continuousOn hc)
      (fun _ hp => (positive_sine (hr _ hp.1)).ne')).congr
        (fun _ _ => cot_eq_cos_div_sin _)

/-- The hypotheses of Theorem 1.2 hold for the moving spherical solution. -/
theorem model [FiniteDimensional ℝ E] [NeZero n] (hd : Module.finrank ℝ E = n+2)
    (he : ‖e‖ = 1) (hF : AncientSphere.Speed F) :
    Embedded F (fun t => cap e (radius (diag F) t)) (fun t => lift e (radius (diag F) t))
      (fun t => point e (radius (diag F) t)) (fun t => inward e (radius (diag F) t))
      (curvatures F e) ∧ BoundedPast F (curvatures F e) ∧ Regular F (curvatures F e) :=
  ⟨embedded hd he hF,bounded_past e hF,regular e hF⟩

/-- Assumption 1.1 for the mean curvature. -/
theorem mean_speed (n : ℕ) [NeZero n] :
    AncientSphere.Speed (fun k : Fin n → ℝ => ∑ i, k i) where
  symmetric k σ := Equiv.sum_comp σ k
  zero := by simp
  pos k hk := Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty
  mono _ _ _ _ h := Finset.sum_le_sum (fun i _ => h i)
  cont := by fun_prop
  smooth := by fun_prop

/-- In particular, Theorem 1.2 applies to the mean curvature flow of
geodesic spheres in every positive dimension. -/
theorem mean_model [FiniteDimensional ℝ E] [NeZero n] (hd : Module.finrank ℝ E = n+2)
    (he : ‖e‖ = 1) :
    let F := fun k : Fin n → ℝ => ∑ i, k i
    times (diag F) = Iio 0 ∧
    ∃ a : E, ‖a‖ = 1 ∧ ∀ t ∈ times (diag F),
      ∃ r ∈ Ioc (0:ℝ) (π/2), range (point e (radius (diag F) t)) = geodesicSphere a r := by
  let F := fun k : Fin n → ℝ => ∑ i, k i
  have hF : AncientSphere.Speed F := mean_speed n
  have hh (k : Fin n → ℝ) (_ : ∀ i, 0 < k i) (r : ℝ) (_ : 0 < r) :
      F (r • k) = r * F k := by simp [F,Finset.mul_sum]
  obtain ⟨x,hx⟩ := exists_equator (by have := NeZero.pos n; omega : 3 ≤ Module.finrank ℝ E) e
  let : Nonempty (equator e) := ⟨⟨x,hx⟩⟩
  let : CompactSpace (equator e) := isCompact_iff_compactSpace.mp (compact_equator e)
  obtain ⟨h,hb,hr⟩ := model hd he hF
  exact ⟨(lemma_3_1_ii hF hh).1,theorem_1_2 hd hF h hb hr⟩

/-- For the mean curvature flow the two images at distinct negative times
are distinct. This gives a moving example in each Euclidean ambient space. -/
theorem moving_mean_example (n : ℕ) [NeZero n] :
    let F := fun k : Fin n → ℝ => ∑ i, k i
    ∃ e : EuclideanSpace ℝ (Fin (n + 2)), ‖e‖ = 1 ∧
      Embedded F (fun t => cap e (radius (diag F) t)) (fun t => lift e (radius (diag F) t))
        (fun t => point e (radius (diag F) t)) (fun t => inward e (radius (diag F) t))
        (curvatures F e) ∧ BoundedPast F (curvatures F e) ∧ Regular F (curvatures F e) ∧
      times (diag F) = Iio 0 ∧
      ∀ s t : ℝ, s < t → t < 0 →
        range (point e (radius (diag F) s)) ≠ range (point e (radius (diag F) t)) := by
  let F := fun k : Fin n → ℝ => ∑ i, k i
  let e : EuclideanSpace ℝ (Fin (n+2)) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+2))) = n+2 := by simp
  have hF : AncientSphere.Speed F := mean_speed n
  have hh (k : Fin n → ℝ) (_ : ∀ i, 0 < k i) (r : ℝ) (_ : 0 < r) :
      F (r • k) = r * F k := by simp [F,Finset.mul_sum]
  obtain ⟨h,hb,hr⟩ := model hd he hF
  obtain ⟨hj,hcos,_⟩ := lemma_3_1_ii hF hh
  refine ⟨e,he,h,hb,hr,hj,?_⟩
  intro s t hst ht hsame
  obtain ⟨x,hx⟩ := exists_equator (by have := NeZero.pos n; omega : 3 ≤ Module.finrank ℝ
    (EuclideanSpace ℝ (Fin (n+2)))) e
  have hs' : s ∈ times (diag F) := by rw [hj]; exact hst.trans ht
  have ht' : t ∈ times (diag F) := by rwa [hj]
  let z := point e (radius (diag F) s) ⟨x,hx⟩
  have hz : z ∈ range (point e (radius (diag F) s)) := ⟨⟨x,hx⟩,rfl⟩
  have hz' : z ∈ range (point e (radius (diag F) t)) := by rwa [← hsame]
  rw [image he (hF.on_diagonal.radius_spec hs').1] at hz
  rw [image he (hF.on_diagonal.radius_spec ht').1] at hz'
  have heq := hz.2.symm.trans hz'.2
  rw [hcos s (hst.trans ht),hcos t ht] at heq
  exact (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst (hF.pos 1 (fun _ => one_pos)))).ne heq

end AncientSphere.Round

