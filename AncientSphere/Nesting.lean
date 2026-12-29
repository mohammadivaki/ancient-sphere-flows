module

public import AncientSphere.Tilt

/-!
# Monotonicity of the enclosed convex bodies
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace
open Real

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : Set ℝ} {K : ℝ → Set E} {M : ℝ → Set (E × E)}
    {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a b : ℝ} {e : E}

theorem Body.has_normal {L : Set E} {S : Set (E × E)} (h : Body L S) :
    S.Nonempty := by
  by_contra hn
  obtain ⟨m,hm⟩ := h.proper
  have hm' : -m ∈ L := h.closedHull _ (fun p hp => (hn ⟨p,hp⟩).elim)
  have hc := hm.2 _ hm'
  rw [inner_neg_left,inner_self_one hm.1] at hc
  norm_num at hc

/-- Inclusion of the two cones whenever the interval admits a shared
geodesic polar chart. -/
theorem nested_of_radii {r : ℝ → E → ℝ}
    (hw : ∀ s ∈ Icc a b, ∀ x ∈ equator e, ∀ z : ℝ,
      x + z • e ∈ K s ↔ cot (r s x) ≤ z)
    (hr : ∀ s ∈ Icc a b, ∀ x ∈ equator e, r s x ∈ Ioo (0:ℝ) π)
    (hanti : ∀ x ∈ equator e, AntitoneOn (fun s => r s x) (Icc a b))
    (he : ‖e‖ = 1) (hab : a ≤ b) (ha : Body (K a) (M a)) (hb : Body (K b) (M b))
    (hpa : HasPole (M a) e) (hpb : HasPole (M b) e) :
    K b ⊆ K a := by
  intro y hy
  let c := ⟪y,e⟫
  let v := y - c • e
  have hid : y = v + c • e := (sub_add_cancel _ _).symm
  have hve : ⟪v,e⟫ = 0 := by simp [v,c,inner_sub_left,real_inner_smul_left,he]
  by_cases hv0 : v = 0
  · rw [hv0,zero_add] at hid
    obtain ⟨p,hp⟩ := hb.has_normal
    have hc := (hb.supports p hp).2 y hy
    rw [hid,real_inner_smul_left] at hc
    rw [hid]
    exact ha.scale (ha.closedHull e (fun q hq => (hpa q hq).le))
      (nonneg_of_mul_nonneg_left hc (hpb p hp))
  have hp := norm_pos_iff.mpr hv0
  let x := ‖v‖⁻¹ • v
  have hx : x ∈ equator e := by
    simp [equator,x,norm_smul,hp.ne',real_inner_smul_left,hve]
  have hxy : x + (‖v‖⁻¹ * c) • e = ‖v‖⁻¹ • y := by
    conv_rhs => rw [hid,smul_add,smul_smul]
  have ha' : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb' : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hm : cot (r b x) ≤ ‖v‖⁻¹ * c := by
    apply (hw b hb' x hx _).mp
    rw [hxy]
    exact hb.scale hy (by positivity)
  have hcot := (cot_order (hr _ ha' _ hx) (hr _ hb' _ hx)).mpr
    (hanti x hx ha' hb' hab)
  have hmem := (hw a ha' x hx _).mpr (hcot.trans hm)
  rw [hxy] at hmem
  simpa [smul_smul,hp.ne'] using ha.scale hmem hp.le

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {P N : ℝ → X → E}

/-- A pole remains interior for a time neighborhood because the compact
parameter space makes the set of times of contact closed. -/
theorem isOpen_pole_times (hI : Icc a b ⊆ J)
    (hN : ContinuousOn (fun p : ℝ × X => N p.1 p.2) (J ×ˢ Set.univ))
    (hM : ∀ s ∈ J, M s = Set.range (fun x => (P s x,N s x))) (e : E) :
    IsOpen {s : Icc a b | HasPole (M s) e} := by
  let B : Set (Icc a b × X) := {p | ⟪e,N p.1 p.2⟫ ≤ 0}
  have hn : Continuous (fun p : Icc a b × X => N p.1 p.2) :=
    hN.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨hI p.1.property,mem_univ _⟩)
  have hb : IsClosed B := isClosed_le (continuous_const.inner hn) continuous_const
  have heq : {s : Icc a b | HasPole (M s) e} = (Prod.fst '' B)ᶜ := by
    ext s
    rw [mem_ofPred,mem_compl_iff,hM _ (hI s.property)]
    simp [HasPole,B,Set.mem_image,Prod.exists]
  rw [heq]
  exact (isClosedMap_fst_of_compactSpace _ hb).isOpen_compl


/-- Cover a compact time interval by polar charts, subdivide into finitely
many subintervals and compose the inclusions on successive subintervals. -/
theorem nested_of_graphs (hJ : Convex ℝ J) (hne : J.Nonempty)
    (hb : ∀ s ∈ J, Body (K s) (M s))
    (hN : ContinuousOn (fun p : ℝ × X => N p.1 p.2) (J ×ˢ Set.univ))
    (hM : ∀ s ∈ J, M s = Set.range (fun x => (P s x,N s x)))
    (hg : ∀ e : E, ‖e‖ = 1 → ∀ a b, a ≤ b → Icc a b ⊆ J →
      (∀ s ∈ Icc a b, HasPole (M s) e) →
      K b ⊆ K a) :
    Nested J K M := by
  refine ⟨hne,hb,?_⟩
  intro a ha b hb' hab
  have hI : Icc a b ⊆ J := hJ.ordConnected.out ha hb'
  let U := fun e : {z : E // ‖z‖ = 1} => {s : Icc a b | HasPole (M s) e.val}
  have ho : ∀ e, IsOpen (U e) := fun e => isOpen_pole_times hI hN hM e.val
  have hcov : Set.univ ⊆ ⋃ e, U e := by
    intro s _
    have hs := hb _ (hI s.property)
    obtain ⟨e,he,r,hr,hpos⟩ := hs.interior
    exact mem_iUnion.mpr ⟨⟨e,he⟩,fun p hp => hr.trans_le (hpos _ (hs.supports _ hp))⟩
  obtain ⟨t,t0,hm,⟨m,hend⟩,hpart⟩ := exists_monotone_Icc_subset_open_cover_Icc hab ho hcov
  have hstep (i : ℕ) : K (t (i+1)) ⊆ K (t i) := by
    obtain ⟨e,he⟩ := hpart i
    have hsub : Icc (t i).val (t (i+1)).val ⊆ Icc a b :=
      Icc_subset_Icc (t i).property.1 (t (i+1)).property.2
    have hp : ∀ s ∈ Icc (t i).val (t (i+1)).val, HasPole (M s) e.val := by
      intro s hs
      exact he (show (⟨s,hsub hs⟩ : Icc a b) ∈ Icc (t i) (t (i+1)) from ⟨hs.1,hs.2⟩)
    have hle : (t i).val ≤ (t (i+1)).val := hm (Nat.le_succ i)
    exact hg e.val e.property _ _ hle (hsub.trans hI) hp
  have ht (i : ℕ) : K (t i) ⊆ K a := by
    induction i with
    | zero => rw [t0]
    | succ i ih => exact (hstep i).trans ih
  rw [← hend m le_rfl]
  exact ht m

end AncientSphere

