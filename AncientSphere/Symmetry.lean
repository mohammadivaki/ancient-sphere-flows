module

public import AncientSphere.Mirror

/-!
# Reflection symmetry and geodesic spheres

The last step of Theorem 1.2. The tilted reflections converge to each reflection
through a great sphere containing the pole. Every latitude is an orbit of these
reflections, and the supporting hemispheres determine the boundary latitude.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {M : Set (E × E)} {e v : E}

/-- Let the inclination tend to zero in the reflection inequality. -/
theorem limit_reflection (bd : Body K M) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (hve : ⟪v,e⟫ = 0)
    (htilt : ∀ᶠ V in 𝓝 v, ‖V‖ = 1 → ⟪e,V⟫ < 0 →
      ∀ x ∈ K, 0 < ⟪x,V⟫ → mirror V x ∈ K)
    (x : E) (hx : x ∈ K) (hp : 0 < ⟪x,v⟫) : mirror v x ∈ K := by
  let W := fun r : ℝ => v - r • e
  let V := fun r : ℝ => ‖W r‖⁻¹ • W r
  have hw : W 0 = v := by simp [W]
  have hwc : Continuous W := by unfold W; fun_prop
  have hw0 : ‖W 0‖ ≠ 0 := by simp [hw, hv]
  have hvc : ContinuousAt V 0 := (hwc.norm.continuousAt.inv₀ hw0).smul hwc.continuousAt
  have hv0 : V 0 = v := by simp [V, hw, hv]
  have hlim : Tendsto V (𝓝[>] 0) (𝓝 v) := by
    simpa only [hv0] using (hvc.continuousWithinAt (s := Ioi 0)).tendsto
  have hwpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < ‖W r‖ :=
    tendsto_nhdsWithin_of_tendsto_nhds hwc.norm.continuousAt |>.eventually
      (lt_mem_nhds (by simp [hw, hv]))
  have hxv : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < ⟪x,V r⟫ :=
    (tendsto_const_nhds.inner hlim).eventually (lt_mem_nhds hp)
  have hmem : ∀ᶠ r in 𝓝[>] (0 : ℝ), mirror (V r) x ∈ K := by
    filter_upwards [self_mem_nhdsWithin, hlim.eventually htilt, hwpos, hxv] with r hr h hW hxV
    refine h ?_ ?_ x hx hxV
    · simp [V, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW.le), hW.ne']
    · change 0 < r at hr
      rw [show V r = ‖W r‖⁻¹ • W r by rfl, real_inner_smul_right]
      apply mul_neg_of_pos_of_neg (inv_pos.mpr hW)
      rw [real_inner_comm, show W r = v - r • e from rfl, inner_sub_left,
        real_inner_smul_left, hve, inner_self_one he]
      linarith
  apply bd.closedHull
  intro p hM
  have hmirror : Tendsto (fun r => mirror (V r) x) (𝓝[>] (0 : ℝ)) (𝓝 (mirror v x)) :=
    continuous_mirror.continuousAt.tendsto.comp (hlim.prodMk_nhds tendsto_const_nhds)
  exact ge_of_tendsto (hmirror.inner tendsto_const_nhds)
    (hmem.mono fun _ hr => (bd.supports p hM).2 _ hr)


/-- The two open halves of the cone, as in Definition 6.2. -/
def plusSide (K : Set E) (v : E) := {x | x ∈ K ∧ 0 < ⟪x,v⟫}
def minusSide (K : Set E) (v : E) := {x | x ∈ K ∧ ⟪x,v⟫ < 0}

theorem mirror_neg (v : E) : mirror (-v) = mirror v := by
  ext x
  simp [mirror, inner_neg_right]

theorem plusSide_neg (K : Set E) (v : E) : plusSide K (-v) = minusSide K v := by
  ext x
  simp [plusSide, minusSide, inner_neg_right]

theorem minusSide_neg (K : Set E) (v : E) : minusSide K (-v) = plusSide K v := by
  ext x
  simp [plusSide, minusSide, inner_neg_right]

/-- At zero inclination the order between star-shaped graphs is inclusion
between their enclosed half-cones. Apply the inequalities for v and −v in turn. -/
theorem reflection_chain (hv : ‖v‖ = 1)
    (hplus : mirror v '' plusSide K v ⊆ minusSide K v)
    (hminus : mirror (-v) '' plusSide K (-v) ⊆ minusSide K (-v)) :
    mirror v '' minusSide K v = plusSide K v := by
  have hh : mirror v '' (mirror v '' plusSide K v) = plusSide K v := by
    rw [Set.image_image]
    simp only [mirror_twice _ _ hv, Set.image_id']
  apply Subset.antisymm
  · calc
      mirror v '' minusSide K v = mirror (-v) '' plusSide K (-v) := by
        rw [mirror_neg, plusSide_neg]
      _ ⊆ minusSide K (-v) := hminus
      _ = plusSide K v := minusSide_neg K v
  · calc
      plusSide K v = mirror v '' (mirror v '' plusSide K v) := hh.symm
      _ ⊆ mirror v '' minusSide K v := Set.image_mono hplus

theorem reflection_invariance
    (hreflect : ∀ v : E, ‖v‖ = 1 → ⟪v,e⟫ = 0 →
      ∀ x ∈ K, 0 < ⟪x,v⟫ → mirror v x ∈ K)
    (v : E) (hv : ‖v‖ = 1) (hve : ⟪v,e⟫ = 0) :
    ∀ x : E, mirror v x ∈ K ↔ x ∈ K := by
  have hside (w : E) (hw : ‖w‖ = 1) (hwe : ⟪w,e⟫ = 0) :
      mirror w '' plusSide K w ⊆ minusSide K w := by
    rintro _ ⟨x, ⟨hx,hp⟩, rfl⟩
    exact ⟨hreflect w hw hwe x hx hp, by rw [mirror_dot w x hw]; exact neg_neg_of_pos hp⟩
  have hm := reflection_chain hv (hside v hv hve)
    (hside (-v) (by rwa [norm_neg]) (by rw [inner_neg_left, hve, neg_zero]))
  have hmem (x : E) (hx : x ∈ K) : mirror v x ∈ K := by
    rcases lt_trichotomy ⟪x,v⟫ 0 with h|h|h
    · exact (hm.subset ⟨x, ⟨hx, h⟩, rfl⟩).1
    · simpa [mirror, h] using hx
    · obtain ⟨y, ⟨hy, _⟩, hxy⟩ := hm.symm.subset (show x ∈ plusSide K v from ⟨hx,h⟩)
      rwa [← hxy, mirror_twice _ _ hv]
  intro x
  exact ⟨fun h => by simpa only [mirror_twice _ _ hv] using hmem _ h, hmem x⟩

/-- The reflection with normal parallel to `x - y` maps `x` to `y`. -/
theorem equal_latitude (hreflect : ∀ v : E, ‖v‖ = 1 → ⟪v,e⟫ = 0 →
      ∀ x ∈ K, 0 < ⟪x,v⟫ → mirror v x ∈ K)
    {x y : E} (hn : ‖x‖ = ‖y‖) (hxy : ⟪x,e⟫ = ⟪y,e⟫) (hx : x ∈ K) : y ∈ K := by
  by_cases h : x = y
  · exact h ▸ hx
  let d := ‖x-y‖
  let v := d⁻¹ • (x-y)
  have hd : 0 < d := norm_sub_pos_iff.mpr h
  have hv : ‖v‖ = 1 := by
    rw [show v = d⁻¹ • (x-y) from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hd.ne'
  have hv0 : ⟪v,e⟫ = 0 := by
    simp [v, real_inner_smul_left, inner_sub_left, hxy]
  have hvx : 2 * ⟪x,v⟫ = d := by
    have hh : 2 * ⟪x,x-y⟫ = d ^ 2 := by
      unfold d
      rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq, hn]
      ring
    unfold v
    rw [real_inner_smul_right]
    field_simp
    exact hh
  have hm := hreflect v hv hv0 x hx (by linarith)
  rwa [mirror, hvx, show v = d⁻¹ • (x-y) from rfl, smul_inv_smul₀ hd.ne',
    sub_sub_cancel] at hm

/-- On a fixed meridian, the supporting hemispheres prescribe a threshold
for the ratio of the axial to the equatorial component. -/
theorem meridian_threshold (bd : Body K M) (he : ‖e‖ = 1)
    (hh : e ∈ polar K) (hin : ∀ p ∈ M, 0 < ⟪e,p.2⟫)
    (hcompact : IsCompact M) (v : E) (hv : ⟪v,e⟫ = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, s • v + t • e ∈ K ↔ c * s ≤ t := by
  have hne : M.Nonempty := by
    by_contra h
    have hneg : -e ∈ K := bd.closedHull _ (fun p hp => (h ⟨p,hp⟩).elim)
    have hbad := hh.2 _ hneg
    rw [inner_neg_left, inner_self_one he] at hbad
    linarith
  let f := fun p : E × E => -⟪v,p.2⟫ / ⟪e,p.2⟫
  have hcont : ContinuousOn f M := by
    unfold f
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => (hin p hp).ne')
  obtain ⟨m, hm, hmax⟩ := hcompact.exists_isMaxOn hne hcont
  have htest (s t : ℝ) (p : E × E) (hp : p ∈ M) :
      0 ≤ ⟪s • v + t • e,p.2⟫ ↔ f p * s ≤ t := by
    unfold f
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, div_mul_eq_mul_div,
      div_le_iff₀ (hin p hp)]
    constructor <;> intro H <;> linarith
  have hmem (s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
      s • v + t • e ∈ K ↔ f m * s ≤ t := by
    refine ⟨fun hk => (htest _ _ _ hm).mp ((bd.supports _ hm).2 _ hk), fun hl => ?_⟩
    exact bd.closedHull _ fun p hp => (htest _ _ p hp).mpr
      ((mul_le_mul_of_nonneg_right (hmax hp) hs).trans hl)
  have hbound := hh.2 _ ((hmem 1 zero_le_one (f m)).mpr (by simp))
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv, inner_self_one he] at hbound
  exact ⟨f m, by linarith, hmem⟩


/-- The final reflection argument of Theorem 1.2. The case `c = 0` is the equator. -/
theorem reflection_symmetry (bd : Body K M) (he : ‖e‖ = 1) (hh : e ∈ polar K)
    (hin : ∀ p ∈ M, 0 < ⟪e,p.2⟫)
    (hdir : ∃ v : E, ‖v‖ = 1 ∧ ⟪v,e⟫ = 0)
    (htilt : ∀ v : E, ‖v‖ = 1 → ⟪v,e⟫ = 0 →
      ∀ᶠ V in 𝓝 v, ‖V‖ = 1 → ⟪e,V⟫ < 0 →
        ∀ x ∈ K, 0 < ⟪x,V⟫ → mirror V x ∈ K)
    (hcompact : IsCompact M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : E, x ∈ K ↔ c * ‖x - ⟪x,e⟫ • e‖ ≤ ⟪x,e⟫ := by
  have hside := fun v hv hve => limit_reflection bd he hv hve (htilt v hv hve)
  have hreflect (v : E) (hv : ‖v‖ = 1) (hve : ⟪v,e⟫ = 0) (x : E) (hx : x ∈ K)
      (_ : 0 < ⟪x,v⟫) := (reflection_invariance hside v hv hve x).mpr hx
  obtain ⟨v, hv, hve⟩ := hdir
  obtain ⟨c, hc, hmer⟩ := meridian_threshold bd he hh hin hcompact v hve
  refine ⟨c, hc, fun x => ?_⟩
  let s := ‖x - ⟪x,e⟫ • e‖
  let t := ⟪x,e⟫
  let y := s • v + t • e
  have hxy : ⟪x,e⟫ = ⟪y,e⟫ := by
    simp [y, t, inner_add_left, real_inner_smul_left, hve, he]
  have hs : 0 ≤ s := norm_nonneg _
  have hn : ‖x‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hs2 : s ^ 2 = ‖x‖ ^ 2 - t ^ 2 := by
      change ‖x - t • e‖ ^ 2 = _
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he,
        Real.norm_eq_abs, mul_one, sq_abs]
      unfold t
      ring
    unfold y
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hve,
      norm_smul, norm_smul, hv, he, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hs2]
    ring
  exact (Iff.intro (equal_latitude hreflect hn hxy)
    (equal_latitude hreflect hn.symm hxy.symm)).trans (hmer s hs t)

end AncientSphere

