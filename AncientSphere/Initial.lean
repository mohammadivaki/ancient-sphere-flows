module

public import AncientSphere.Proposition64
public import AncientSphere.Motion

/-!
# Initial comparison in Lemma 6.5

The reflected graph and the original graph describe the same boundary in two
frames. On the reflected half of the graph, Proposition 6.4 compares their
heights above the common equator.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {e V : E} {F : (Fin n → ℝ) → ℝ} {a b d α : ℝ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)}

private theorem unit_arc {x : E} (he : ‖e‖ = 1) (hx : x ∈ equator e) (r : ℝ) :
    ‖Graph.arc e x r‖ = 1 := by
  have heX : ⟪e,x⟫ = 0 := by rw [real_inner_comm, hx.2]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Graph.arc, norm_add_sq_real, norm_smul, norm_smul, he, hx.1, mul_one, mul_one,
    real_inner_smul_left, real_inner_smul_right, heX, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  linarith [cos_sq_add_sin_sq r]

private theorem arc_cotangent {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) π) (e x : E) :
    Graph.arc e x r = sin r • (x + cot r • e) := by
  rw [Graph.arc, smul_add, smul_smul, cot_eq_cos_div_sin,
    mul_div_cancel₀ _ (sin_pos_of_mem_Ioo hr).ne', add_comm]

private theorem equator_component (he : ‖e‖ = 1) (x : E)
    (hx : x - ⟪x,e⟫ • e ≠ 0) : ‖x - ⟪x,e⟫ • e‖⁻¹ • (x - ⟪x,e⟫ • e) ∈ equator e := by
  have hp := norm_pos_iff.mpr hx
  simp [equator, norm_smul, hp.ne', real_inner_smul_left, inner_sub_left, he]


private theorem large_height (he : ‖e‖ = 1) (hab : a ≤ b)
    {w : Graph.Solution F e a b} (hw : Represents K (LinearIsometryEquiv.refl ℝ E) w)
    (bd : Body (K a) (M a)) (hi : HasPole (M a) e) (Y : E) :
    ∃ c : ℝ, 0 < c ∧ c • e - Y ∈ K a := by
  let v := -Y - ⟪-Y,e⟫ • e
  have heq (c : ℝ) : c • e - Y = v + (c + ⟪-Y,e⟫) • e := by
    unfold v
    module
  by_cases hv : v = 0
  · let c := |⟪-Y,e⟫| + 1
    have hc : 0 < c := by unfold c; positivity
    refine ⟨c, hc, ?_⟩
    rw [heq, hv, zero_add]
    exact bd.scale (bd.closedHull e (fun p hp => (hi p hp).le))
      (show 0 ≤ c + ⟪-Y,e⟫ by unfold c; linarith [neg_le_abs ⟪-Y,e⟫])
  let z := ‖v‖⁻¹ • v
  have hz : z ∈ equator e := equator_component he (-Y) hv
  have hvp := norm_pos_iff.mpr hv
  let c := max 1 (cot (w.r a z) * ‖v‖ - ⟪-Y,e⟫)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk : cot (w.r a z) ≤ (c + ⟪-Y,e⟫) / ‖v‖ :=
    (le_div_iff₀ hvp).mpr (by unfold c; linarith [le_max_right (1 : ℝ) (cot (w.r a z) * ‖v‖ - ⟪-Y,e⟫)])
  have hmem : z + ((c + ⟪-Y,e⟫) / ‖v‖) • e ∈ K a :=
    (hw _ ⟨le_rfl,hab⟩ z hz _).mpr hk
  refine ⟨c, hc, ?_⟩
  rw [heq]
  have h := bd.scale hmem hvp.le
  unfold z at h
  rw [smul_add, smul_inv_smul₀ hvp.ne', smul_smul, mul_div_cancel₀ _ hvp.ne'] at h
  exact h


private theorem graph_boundary (he : ‖e‖ = 1) (hab : a ≤ b)
    {w : Graph.Solution F e a b} (hw : Represents K (LinearIsometryEquiv.refl ℝ E) w)
    (bd : Body (K a) (M a)) (hi : HasPole (M a) e)
    {X Y : E} (hX : ‖X‖ = 1) (hK : X ∈ K a)
    (hmin : ∀ s : ℝ, 0 < s → X - s • Y ∉ K a) :
    ∃ z ∈ equator e, Graph.arc e z (w.r a z) = X := by
  obtain ⟨c,hc,hmem⟩ := large_height he hab hw bd hi Y
  have hn (s : ℝ) (hs : 0 < s) : X - s • e ∉ K a := by
    intro h
    apply hmin (s / c) (by positivity)
    have hsplit : X - (s / c) • Y = X - s • e + (s / c) • (c • e - Y) := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ hc.ne']
      abel
    rw [hsplit]
    apply bd.closedHull
    intro p hp
    rw [inner_add_left, real_inner_smul_left]
    exact add_nonneg ((bd.supports p hp).2 _ h)
      (mul_nonneg (by positivity) ((bd.supports p hp).2 _ hmem))
  let t := ⟪X,e⟫
  let v := X - t • e
  have hs : X = v + t • e := (sub_add_cancel _ _).symm
  have hv : v ≠ 0 := by
    intro hv0
    rw [hv0, zero_add] at hs
    have ht : 0 ≤ t := by
      have hne : (M a).Nonempty := by
        by_contra hb
        obtain ⟨m,hm⟩ := bd.proper
        have hbad := hm.2 (-m) (bd.closedHull _ (fun p hp => (hb ⟨p,hp⟩).elim))
        rw [inner_neg_left, inner_self_one hm.1] at hbad
        linarith
      obtain ⟨p,hp⟩ := hne
      have htest := (bd.supports _ hp).2 _ hK
      rw [hs,real_inner_smul_left] at htest
      exact nonneg_of_mul_nonneg_left htest (hi p hp)
    rw [hs, norm_smul, he, mul_one, Real.norm_of_nonneg ht] at hX
    apply hn t (by linarith)
    rw [hs, sub_self]
    exact bd.closedHull _ (by simp)

  let z := ‖v‖⁻¹ • v
  have hz : z ∈ equator e := equator_component he X hv
  have hvp := norm_pos_iff.mpr hv
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  let r := w.r a z
  have hscale : z + (t / ‖v‖) • e = ‖v‖⁻¹ • X := by
    conv_rhs => rw [hs, smul_add, smul_smul, inv_mul_eq_div]
  have hcot : cot r ≤ t / ‖v‖ := by
    apply (hw _ ha z hz _).mp
    rw [hscale]
    exact bd.scale hK (by positivity)
  have heq : cot r = t / ‖v‖ := by
    apply hcot.eq_or_lt.resolve_right
    intro hl
    have hph : 0 < t - cot r * ‖v‖ := sub_pos.mpr ((lt_div_iff₀ hvp).mp hl)
    apply hn _ hph
    have hq : z + cot r • e ∈ K a := (hw _ ha z hz _).mpr le_rfl
    have heq' : X - (t - cot r * ‖v‖) • e = ‖v‖ • (z + cot r • e) := by
      unfold z
      rw [smul_add, smul_inv_smul₀ hvp.ne', hs]
      module
    rw [heq']
    exact bd.scale hq hvp.le
  have hr : r ∈ Ioo (0 : ℝ) π := w.radius a ha z hz
  have hh : Graph.arc e z r = (sin r * ‖v‖⁻¹) • X := by
    rw [arc_cotangent hr, heq, hscale, smul_smul]
  have hsine := sin_pos_of_mem_Ioo hr
  have heq' := congrArg norm hh
  rw [unit_arc he hz, norm_smul, hX, mul_one, Real.norm_of_nonneg (by positivity)] at heq'
  rw [← heq', one_smul] at hh
  exact ⟨z,hz,hh⟩


/-- The initial one-sided comparison in Lemma 6.5 follows from Proposition 6.4
after expressing the reflected point in the original polar coordinates. -/
theorem initial
    (he : ‖e‖ = 1) (hv : ‖V‖ = 1) (hd : 0 < d) (htilt : d ≤ -⟪e,V⟫)
    (ha : 0 ≤ α) (ha' : α ≤ d / (2 * π)) (hab : a ≤ b)
    (w u : Graph.Solution F e a b)
    (hw : Represents K (LinearIsometryEquiv.refl ℝ E) w)
    (hu : Represents K (reflecting V hv) u)
    (bd : Body (K a) (M a)) (hi : HasPole (M a) e)
    (_hV : HasPole (M a) (mirror V e))
    (hb : ∀ x ∈ equator e, π/2 - w.r a x ∈ Icc 0 (π/4))
    (hlip : ∀ x ∈ equator e, ∀ y ∈ equator e,
      |w.r a x - w.r a y| ≤ α * (2 * arcsin (‖x-y‖/2)))
    (x : E) (hx : x ∈ equator e)
    (hs : ⟪x + cot (u.r a x) • e,V⟫ ≤ 0) : u.r a x ≤ w.r a x := by
  have ht : a ∈ Icc a b := ⟨le_rfl,hab⟩
  let r := u.r a x
  have hr : r ∈ Ioo (0 : ℝ) π := u.radius a ht x hx
  have hsine := sin_pos_of_mem_Ioo hr
  rcases hs.eq_or_lt with heq|hp
  · have hm : mirror V (x + cot r • e) ∈ K a := (hu a ht x hx _).mpr le_rfl
    change ⟪x + cot r • e,V⟫ = 0 at heq
    simp only [mirror, heq, mul_zero, zero_smul, sub_zero] at hm
    exact (cot_order (w.radius _ ht _ hx) hr).mp ((hw a ht x hx _).mp hm)

  let L := reflecting V hv
  let X := L (Graph.arc e x r)
  have heX : X = sin r • L (x + cot r • e) := by
    unfold X
    rw [arc_cotangent hr, map_smul]
  have hX : ‖X‖ = 1 := by rw [show X = L _ from rfl, L.norm_map, unit_arc he hx]
  have hK : X ∈ K a := by
    rw [heX]
    exact bd.scale ((hu a ht x hx _).mpr le_rfl) hsine.le
  have hmin (s : ℝ) (hs : 0 < s) : X - s • L e ∉ K a := by
    intro hm
    have hsplit : X - s • L e = sin r • L (x + (cot r - s / sin r) • e) := by
      rw [heX, map_add, map_add, map_smul, map_smul, smul_add, smul_add,
        smul_smul, smul_smul, mul_sub, mul_div_cancel₀ _ hsine.ne']
      module
    rw [hsplit] at hm
    have hscaled := bd.scale hm (inv_pos.mpr hsine).le
    rw [inv_smul_smul₀ hsine.ne'] at hscaled
    exact (sub_lt_self _ (div_pos hs hsine)).not_ge ((hu a ht x hx _).mp hscaled)
  obtain ⟨z,hz,hzX⟩ := graph_boundary he hab hw bd hi hX hK hmin
  let f := fun y => π / 2 - w.r a y
  have hf (y : E) : π / 2 - f y = w.r a y := by unfold f; ring
  have hLip : ∀ z ∈ equator e, ∀ y ∈ equator e, |f z - f y| ≤ α * (2 * arcsin (‖z-y‖/2)) := by
    intro z hz y hy
    rw [show f z - f y = -(w.r a z - w.r a y) by unfold f; ring, abs_neg]
    exact hlip z hz y hy
  have hplus : 0 < ⟪Graph.arc e z (π/2 - f z),V⟫ := by
    rw [hf, hzX, heX, real_inner_smul_left]
    exact mul_pos hsine (by
      change 0 < ⟪mirror V (x + cot r • e),V⟫
      rw [mirror_dot _ _ hv]
      exact neg_pos.mpr hp)
  have hmirror : mirror V (Graph.arc e z (π/2 - f z)) = Graph.arc e x r := by
    rw [hf, hzX]
    exact mirror_twice _ _ hv
  have h := proposition_6_4 he hv hd htilt ha ha' hb hLip hz hx hr hplus hmirror
  exact h.trans_eq (hf x)

end AncientSphere

