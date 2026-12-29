module

public import AncientSphere.Mirror
public import AncientSphere.Comparison
public import AncientSphere.Continue
public import AncientSphere.Symmetry

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real

/-- The orthogonal change of frame for the reflected graph. -/
def reflecting (V : E) (hv : ‖V‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toFun := mirror V
  invFun := mirror V
  left_inv := fun x => mirror_twice V x hv
  right_inv := fun x => mirror_twice V x hv
  map_add' x y := by simpa using mirror_add_smul V x y 1
  map_smul' c x := by simpa [mirror] using mirror_add_smul V 0 x c
  norm_map' x := mirror_norm V x hv

lemma Body.scale {K : Set E} {M : Set (E × E)} (h : Body K M)
    {x : E} (hx : x ∈ K) {r : ℝ} (hr : 0 ≤ r) : r • x ∈ K := by
  apply h.closedHull
  intro p hp
  rw [real_inner_smul_left]
  exact mul_nonneg hr ((h.supports p hp).2 x hx)

/-- One-sided reflection, in terms of the enclosed body. -/
def Reflects (K : Set E) (V : E) := ∀ x ∈ K, 0 < ⟪x,V⟫ → mirror V x ∈ K

theorem cot_strict : StrictAntiOn cot (Ioo (0:ℝ) π) := by
  intro x hx y hy hxy
  rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,div_lt_div_iff₀
    (sin_pos_of_mem_Ioo hy) (sin_pos_of_mem_Ioo hx)]
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) (show y-x < π by linarith [hx.1,hy.2])
  rw [sin_sub] at hs
  linarith

theorem cot_order {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) π) (hy : y ∈ Ioo (0:ℝ) π) :
    cot x ≤ cot y ↔ y ≤ x := by
  constructor
  · intro h
    exact le_of_not_gt fun h' => (cot_strict hx hy h').not_ge h
  · exact cot_strict.antitoneOn hy hx

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a b : ℝ} {e V : E}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)}

/-- In polar coordinates the ray through the graph is x + cot(r) e. -/
def Represents (K : ℝ → Set E) (L : E ≃ₗᵢ[ℝ] E) (w : Graph.Solution F e a b) : Prop :=
  ∀ t ∈ Icc a b, ∀ x ∈ equator e, ∀ z : ℝ, L (x + z • e) ∈ K t ↔ cot (w.r t x) ≤ z

/-- The moving domain is the part of the reflected graph on the negative side.
On its boundary the two radial functions agree. -/
theorem preserve_graph [FiniteDimensional ℝ E] [NeZero n] (hF : Speed F)
    (u w : Graph.Solution F e a b) (he : ‖e‖ = 1) (hv : ‖V‖ = 1)
    {δ : ℝ} (hpos : 0 < δ) (hd : δ ≤ π/4)
    (hlo : ∀ t ∈ Icc a b, ∀ x ∈ equator e, δ ≤ w.r t x)
    (htilt : ⟪e,V⟫ < 0) (hab : a ≤ b) (hh : ∀ t ∈ Icc a b, e ∈ polar (K t))
    (hu : Represents K (reflecting V hv) u)
    (hw : Represents K (LinearIsometryEquiv.refl ℝ E) w)
    (hstart : ∀ z ∈ equator e, ⟪z + cot (u.r a z) • e,V⟫ ≤ 0 → u.r a z ≤ w.r a z) (x : E) (hx : x ∈ equator e)
    (hs : ⟪x + cot (u.r b x) • e,V⟫ ≤ 0) : u.r b x ≤ w.r b x := by
  let φ : ℝ × E → ℝ := fun p => ⟪p.2 + cot (u.r p.1 p.2) • e,V⟫
  have hc : ContinuousOn φ (Icc a b ×ˢ equator e) := by
    have hc' : ContinuousOn (fun p : ℝ × E => cot (u.r p.1 p.2)) (Icc a b ×ˢ equator e) := by
      simp only [cot_eq_cos_div_sin]
      exact (continuous_cos.comp_continuousOn u.rc).div (continuous_sin.comp_continuousOn u.rc)
        (fun p hp => (sin_pos_of_mem_Ioo (u.radius _ hp.1 _ hp.2)).ne')
    exact (continuous_snd.continuousOn.add (hc'.smul continuousOn_const)).inner continuousOn_const
  have hmem (t : ℝ) (ht : t ∈ Icc a b) (y : E) (hy : y ∈ equator e) :
      mirror V (y + cot (u.r t y) • e) ∈ K t := (hu _ ht _ hy _).mpr le_rfl
  have hside (t : ℝ) (ht : t ∈ Icc a b) (y : E) (hy : y ∈ equator e)
      (hz : φ (t,y) = 0) : u.r t y ≤ w.r t y := by
    apply (cot_order (w.radius _ ht _ hy) (u.radius _ ht _ hy)).mp
    apply (hw _ ht _ hy _).mp
    have hm := hmem _ ht _ hy
    change ⟪y + cot (u.r t y) • e,V⟫ = 0 at hz
    simpa [mirror,hz] using hm
  refine Graph.compare hF u w hpos hd hlo hc hstart hside ?_ hab x hx hs
  · intro t ht y hy hz
    have hm := (hh t ht).2 _ (hmem _ ht _ hy)
    rw [mirror,inner_sub_left,real_inner_smul_left,inner_add_left,hy.2,real_inner_smul_left,
      inner_self_one he,real_inner_comm e V] at hm
    have hπ : π/2 ∈ Ioo (0:ℝ) π := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
    apply (cot_order hπ (u.radius _ ht _ hy)).mp
    rw [cot_eq_cos_div_sin (π/2),cos_pi_div_two,zero_div]
    change ⟪y + cot (u.r t y) • e,V⟫ ≤ 0 at hz
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hz htilt.le]


/-- Once comparison holds on the moving cap, it holds for the whole reflected part
of the enclosed body. A meridian can also enter the cap across the mirror. -/
theorem preserve_body [FiniteDimensional ℝ E] [NeZero n] (hF : Speed F)
    (u w : Graph.Solution F e a b) (he : ‖e‖ = 1) (hv : ‖V‖ = 1)
    {δ : ℝ} (hpos : 0 < δ) (hd : δ ≤ π/4)
    (hlo : ∀ t ∈ Icc a b, ∀ x ∈ equator e, δ ≤ w.r t x)
    (htilt : ⟪e,V⟫ < 0) (hab : a ≤ b) (hh : ∀ t ∈ Icc a b, e ∈ polar (K t))
    (hu : Represents K (reflecting V hv) u)
    (hw : Represents K (LinearIsometryEquiv.refl ℝ E) w)
    (hstart : ∀ z ∈ equator e, ⟪z + cot (u.r a z) • e,V⟫ ≤ 0 → u.r a z ≤ w.r a z) (bd : Body (K b) (M b)) (hin : HasPole (M b) e) :
    Reflects (K b) V := by
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have meridian (x : E) (hx : x ∈ equator e) (q : ℝ)
      (hq : ⟪x + q • e,V⟫ < 0) (hm : mirror V (x + q • e) ∈ K b) :
      x + q • e ∈ K b := by
    have huq := (hu b hb x hx q).mp hm
    apply (hw b hb x hx q).mpr
    rcases le_or_gt ⟪x + cot (u.r b x) • e,V⟫ 0 with hs|hs
    · have hcomp := preserve_graph hF u w he hv hpos hd hlo htilt hab hh hu hw hstart x hx hs
      exact ((cot_order (w.radius _ hb _ hx) (u.radius _ hb _ hx)).mpr hcomp).trans huq
    · have hc : Continuous (fun z : ℝ => ⟪x + z • e,V⟫) := by fun_prop
      obtain ⟨z,hz,h0⟩ := intermediate_value_Icc' huq hc.continuousOn ⟨hq.le,hs.le⟩
      change ⟪x + z • e,V⟫ = 0 at h0
      have hm' : mirror V (x + z • e) ∈ K b := (hu _ hb _ hx _).mpr hz.1
      rw [mirror,h0, mul_zero,zero_smul,sub_zero] at hm'
      exact ((hw _ hb _ hx _).mp hm').trans hz.2
  intro z hz hpos
  let y := mirror V z
  have hneg : ⟪y,V⟫ < 0 := by rw [show y = mirror V z from rfl,mirror_dot V z hv]; linarith
  let c := ⟪y,e⟫
  let v := y - c • e
  have hy : y = v + c • e := (sub_add_cancel _ _).symm
  have hve : ⟪v,e⟫ = 0 := by simp [v,c,inner_sub_left,real_inner_smul_left,he]
  change y ∈ K b
  by_cases hv0 : v = 0
  · rw [hv0,zero_add] at hy
    rw [hy,real_inner_smul_left] at hneg
    have hc : 0 ≤ c := le_of_not_gt fun hlt =>
      hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos hlt.le htilt.le)
    rw [hy]
    exact bd.scale (bd.closedHull e fun p hp => (hin _ hp).le) hc
  have hp := norm_pos_iff.mpr hv0
  let x := ‖v‖⁻¹ • v
  have hx : x ∈ equator e := by
    simp [equator,x,norm_smul,hp.ne',real_inner_smul_left,hve]
  have hid : x + (‖v‖⁻¹ * c) • e = ‖v‖⁻¹ • y := by
    conv_rhs => rw [hy,smul_add,smul_smul]
  have hw' := meridian x hx (‖v‖⁻¹ * c) (by
    rw [hid,real_inner_smul_left]; exact mul_neg_of_pos_of_neg (by positivity) hneg)
    (by
      rw [hid]
      change reflecting V hv (‖v‖⁻¹ • y) ∈ K b
      rw [map_smul]
      have hmy : reflecting V hv y = z := mirror_twice _ _ hv
      rw [hmy]
      exact bd.scale hz (by positivity))
  rw [hid] at hw'
  simpa [smul_smul,hp.ne'] using bd.scale hw' hp.le

end AncientSphere

