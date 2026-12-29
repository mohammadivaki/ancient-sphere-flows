module

public import AncientSphere.LocalChart

/-!
# Local defining functions of the evolving boundary

We adjoin the radial direction and the fixed normal at the base point to
a material chart. The final coordinate of the inverse vanishes on the
hypersurface. Compactness and injectivity exclude any other sheet near the
base point.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {P N : ℝ → Y → E} {t : ℝ} {y : Y} {J : Set ℝ}

omit [InnerProductSpace ℝ E] in
/-- The compact material space prevents labels far from y from approaching
the same position at nearby times. -/
theorem local_labels [CompactSpace Y] (hJ : IsOpen J) (ht : t ∈ J)
    (hc : ContinuousOn (Function.uncurry P) (J ×ˢ univ)) (hi : Function.Injective (P t))
    {R : ℝ × Y → Prop} (hr : ∀ᶠ q in 𝓝 (t,y), R q) :
    ∀ᶠ q in 𝓝 (t,P t y), ∀ i, P q.1 i = q.2 → R (q.1,i) := by
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hJ.mem_nhds ht)
  let A := Metric.closedBall t δ ×ˢ (univ : Set Y)
  let B := A ∩ (interior {q | R q})ᶜ
  have hb : IsCompact B := ((isCompact_closedBall _ _).prod isCompact_univ).inter_right
    isOpen_interior.isClosed_compl
  let G := fun z : ℝ × Y => (z.1,P z.1 z.2)
  have hg : IsCompact (G '' B) := hb.image_of_continuousOn
    (continuousOn_fst.prodMk (hc.mono fun _ hz => ⟨hs hz.1.1,mem_univ _⟩))
  have hnot : (t,P t y) ∉ G '' B := by
    rintro ⟨⟨s,i⟩,⟨_,hn⟩,he⟩
    have hs' : s = t := congrArg Prod.fst he
    subst s
    have hi' : i = y := hi (congrArg Prod.snd he)
    subst i
    exact hn (mem_interior_iff_mem_nhds.mpr hr)
  have hd : ∀ᶠ q : ℝ × E in 𝓝 (t,P t y), q.1 ∈ Metric.closedBall t δ :=
    continuous_fst.continuousAt.eventually (Metric.closedBall_mem_nhds t hδ)
  filter_upwards [hd,hg.isClosed.isOpen_compl.eventually_mem hnot] with z hz hn i he
  apply interior_subset (s := {q | R q})
  by_contra hb'
  exact hn ⟨(z.1,i),⟨⟨hz,mem_univ _⟩,hb'⟩,Prod.ext rfl he⟩

namespace LocalChart

private abbrev Ext (n : ℕ) := V n × ℝ × ℝ
private def base (n : ℕ) (t : ℝ) : Ext n := ((t,0),0,0)

variable (A : LocalChart J P N y n)

private def extend (t : ℝ) (u : Ext n) : ℝ × E :=
  (u.1.1,(1+u.2.1) • pull A.p P u.1 + u.2.2 • N t y)

private theorem extend_base (t : ℝ) : A.extend t (base n t) = (t,P t y) := by
  simp [extend,base,pull,A.center]

variable (hJ : IsOpen J) (ht : t ∈ J)

include hJ ht

private theorem extend_smooth : ContDiffAt ℝ ∞ (A.extend t) (base n t) := by
  have h := (A.smoothX hJ ht A.zero).self_of_nhds
  exact contDiffAt_fst.fst.prodMk ((contDiffAt_const.add contDiffAt_snd.fst).smul
    (h.comp (base n t) contDiffAt_fst) |>.add (contDiffAt_snd.snd.smul contDiffAt_const))

private theorem extend_deriv (u : Ext n) :
    fderiv ℝ (A.extend t) (base n t) u =
      (u.1.1,fderiv ℝ (pull A.p P) (t,0) u.1 + u.2.1 • P t y + u.2.2 • N t y) := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := base n t)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := base n t)
  have hx := (A.smoothX hJ ht A.zero).diff.hasFDerivAt
  have hh := hf.fst.prodMk (((hs.fst.const_add (1:ℝ)).smul (hx.comp (base n t) hf)).add
    (hs.snd.smul (hasFDerivAt_const (N t y) (base n t))))
  rw [show fderiv ℝ (A.extend t) (base n t) = _ from hh.fderiv]
  change (u.1.1,((1+(0:ℝ)) • fderiv ℝ (pull A.p P) (t,0) u.1 +
    u.2.1 • P t (A.p 0)) + ((0:ℝ) • (0:E) + u.2.2 • N t y)) = _
  rw [A.center,add_zero,one_smul,zero_smul,zero_add]

private theorem extend_spatial (w : D n) (a b : ℝ) :
    fderiv ℝ (A.extend t) (base n t) ((0,w),a,b) =
      (0,jacobian P A.p t 0 w + a • P t y + b • N t y) := by
  rw [A.extend_deriv hJ ht,jacobian_eq (A.smoothX hJ ht A.zero).diff]
  rfl

private theorem radial (hp : ∀ i, ‖P t i‖ = 1) (w : D n) :
    ⟪P t y,jacobian P A.p t 0 w⟫ = 0 := by
  have hd : HasDerivAt (fun s : ℝ => s • w) w 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have he : HasDerivAt (fun s : ℝ => P t (A.p (s • w))) (jacobian P A.p t 0 w) 0 :=
    ((A.sliceX hJ ht A.zero).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _
      hd (by simp)
  have hh : HasDerivAt (fun s : ℝ => ⟪P t (A.p (s • w)),P t (A.p (s • w))⟫) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => inner_self_one (hp _))
  have ht' := (he.inner ℝ he).unique hh
  rw [zero_smul,A.center,real_inner_comm _ (P t y)] at ht'
  rw [real_inner_comm]
  linarith

omit hJ in
private theorem normal_orthogonal (w : D n) : ⟪N t y,jacobian P A.p t 0 w⟫ = 0 := by
  simpa only [A.center] using A.tangent t ht 0 A.zero w

variable [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = n+2)
  (hp : ∀ s ∈ J, ∀ i, ‖P s i‖ = 1) (hn : ‖N t y‖ = 1) (ho : ⟪P t y,N t y⟫ = 0)

include dim hp hn ho

private theorem invertible : (fderiv ℝ (A.extend t) (base n t)).IsInvertible := by
  let L := fderiv ℝ (A.extend t) (base n t)
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨⟨s,w⟩,a,b⟩ he
    have hs : s = 0 := by
      have hh := congrArg Prod.fst he
      rw [show L = _ from rfl, A.extend_deriv hJ ht] at hh
      exact hh
    subst s
    have hh := congrArg Prod.snd he
    rw [show L = _ from rfl,A.extend_spatial hJ ht] at hh
    change jacobian P A.p t 0 w + a • P t y + b • N t y = 0 at hh
    have ha := congrArg (fun v => ⟪P t y,v⟫) hh
    simp only [inner_add_right,real_inner_smul_right,inner_self_one (hp t ht y),
      A.radial hJ ht (hp t ht),ho,mul_zero,mul_one,add_zero,zero_add,inner_zero_right] at ha
    subst a
    rw [zero_smul,add_zero] at hh
    have hb := congrArg (fun v => ⟪N t y,v⟫) hh
    simp only [inner_add_right,real_inner_smul_right,inner_self_one hn,
      A.normal_orthogonal ht,mul_one,zero_add,inner_zero_right] at hb
    subst b
    rw [zero_smul,add_zero] at hh
    have hw : w = 0 := A.regular t ht 0 A.zero (hh.trans (map_zero _).symm)
    subst w
    rfl
  have hd : Module.finrank ℝ (Ext n) = Module.finrank ℝ (ℝ × E) := by
    simp [Ext,V,D,Module.finrank_prod,dim,Nat.add_assoc]
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := L.toLinearMap)).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

private theorem inverse :
    ∃ B : ℝ × E → Ext n, ContDiffAt ℝ ∞ B (t,P t y) ∧ B (t,P t y) = base n t ∧
      (∀ᶠ u in 𝓝 (base n t), B (A.extend t u) = u) ∧
      (∀ᶠ z in 𝓝 (t,P t y), A.extend t (B z) = z) := by
  obtain ⟨L,hL⟩ := A.invertible hJ ht dim hp hn ho
  have hc := A.extend_smooth hJ ht
  have hd : HasFDerivAt (A.extend t) (L : Ext n →L[ℝ] ℝ × E) (base n t) := by
    rw [hL]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  let e := hc.toOpenPartialHomeomorph (A.extend t) hd (by simp)
  have he : base n t ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have h₀ : e (base n t) = (t,P t y) := A.extend_base t
  have ht' : (t,P t y) ∈ e.target := h₀ ▸ e.map_source he
  have hb : e.symm (t,P t y) = base n t := by rw [← h₀]; exact e.left_inv he
  refine ⟨e.symm,?_,hb,(e.open_source.eventually_mem he).mono (fun _ hu => e.left_inv hu),
    (e.open_target.eventually_mem ht').mono (fun _ hz => e.right_inv hz)⟩
  apply e.contDiffAt_symm (f₀' := L) ht'
  · rw [hb]
    exact hd
  · rw [hb]
    exact hc

omit hJ ht dim hp hn ho [FiniteDimensional ℝ E] in
private theorem local_left {B : ℝ × E → Ext n}
    (hl : ∀ᶠ u in 𝓝 (base n t), B (A.extend t u) = u) :
    ∀ᶠ z : ℝ × Y in 𝓝 (t,y), B (z.1,P z.1 z.2) = ((z.1,A.p.symm z.2),0,0) := by
  have hs : ContinuousAt (fun z : ℝ × Y => ((z.1,A.p.symm z.2),0,0) : ℝ × Y → Ext n)
      (t,y) :=
    (continuousAt_fst.prodMk ((A.p.symm.continuousAt A.mem_target).comp continuousAt_snd)).prodMk
      continuousAt_const
  have he : Tendsto (fun z : ℝ × Y => ((z.1,A.p.symm z.2),0,0) : ℝ × Y → Ext n)
      (𝓝 (t,y)) (𝓝 (base n t)) := by
    simpa [base,A.symm_center] using hs.tendsto
  have htgt : ∀ᶠ z : ℝ × Y in 𝓝 (t,y), z.2 ∈ A.p.target :=
    continuousAt_snd.eventually (A.p.open_target.eventually_mem A.mem_target)
  filter_upwards [he.eventually hl,htgt] with z hz hzt
  simpa [extend,pull,A.p.right_inv hzt] using hz

omit dim hn ho [FiniteDimensional ℝ E] in
private theorem local_right {B : ℝ × E → Ext n} (hc : ContDiffAt ℝ ∞ B (t,P t y))
    (h₀ : B (t,P t y) = base n t) (hr : ∀ᶠ z in 𝓝 (t,P t y), A.extend t (B z) = z) :
    ∀ᶠ z in 𝓝 (t,P t y), ‖z.2‖ = 1 → (B z).2.2 = 0 → z.2 ∈ range (P z.1) := by
  have ha : ∀ᶠ z in 𝓝 (t,P t y), 0 < 1+(B z).2.1 :=
    (continuousAt_const.add hc.continuousAt.snd.fst).eventually
      (lt_mem_nhds (by simp [h₀,base]))
  have htime : ∀ᶠ z : ℝ × E in 𝓝 (t,P t y), z.1 ∈ J :=
    continuousAt_fst.eventually (hJ.eventually_mem ht)
  filter_upwards [hr,ha,htime] with z hz hpos ht' hu hzero
  have h₁ : (B z).1.1 = z.1 := congrArg Prod.fst hz
  have h₂ : (1+(B z).2.1) • P (B z).1.1 (A.p (B z).1.2) + (B z).2.2 • N t y = z.2 :=
    congrArg Prod.snd hz
  rw [h₁,hzero,zero_smul,add_zero] at h₂
  have norm := congrArg (fun v => ‖v‖) h₂
  rw [norm_smul,hp z.1 ht',mul_one,Real.norm_of_nonneg hpos.le,hu] at norm
  rw [norm,one_smul] at h₂
  exact ⟨_,h₂⟩

private theorem gradient {B : ℝ × E → Ext n} (hc : ContDiffAt ℝ ∞ B (t,P t y))
    (hl : ∀ᶠ u in 𝓝 (base n t), B (A.extend t u) = u) (v : E) :
    fderiv ℝ (fun z => (B z).2.2) (t,P t y) (0,v) = ⟪v,N t y⟫ := by
  have he : B ∘ A.extend t =ᶠ[𝓝 (base n t)] id := hl
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [A.extend_base]; exact hc.differentiableAt (by simp))
    ((A.extend_smooth hJ ht).differentiableAt (by simp)),A.extend_base,fderiv_id] at h
  obtain ⟨L,hL⟩ := A.invertible hJ ht dim hp hn ho
  obtain ⟨⟨⟨s,w⟩,a,b⟩,heq⟩ := L.surjective (0,v)
  change (L : Ext n →L[ℝ] ℝ × E) ((s,w),a,b) = (0,v) at heq
  rw [hL] at heq
  have hs : s = 0 := by
    have hh := congrArg Prod.fst heq
    rw [A.extend_deriv hJ ht] at hh
    exact hh
  subst s
  have hb : fderiv ℝ B (t,P t y) (0,v) = ((0,w),a,b) := by
    have hh := DFunLike.congr_fun h ((0,w),a,b)
    rw [ContinuousLinearMap.comp_apply,heq] at hh
    exact hh
  rw [(hc.differentiableAt (by simp)).hasFDerivAt.snd.snd.fderiv]
  change (fderiv ℝ B (t,P t y) (0,v)).2.2 = _
  rw [hb]
  have hv := congrArg Prod.snd heq
  rw [A.extend_spatial hJ ht] at hv
  change jacobian P A.p t 0 w + a • P t y + b • N t y = v at hv
  rw [← hv,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_self_one hn,ho,real_inner_comm (N t y),A.normal_orthogonal ht]
  simp

include A in
/-- The last coordinate of the local inverse is a normalized smooth
defining function in space and time. -/
theorem definedAt [CompactSpace Y] (hc : ContinuousOn (Function.uncurry P) (J ×ˢ univ))
    (hi : Function.Injective (P t)) : DefinedAt P N t y := by
  obtain ⟨B,hB,h₀,hl,hr⟩ := A.inverse hJ ht dim hp hn ho
  refine ⟨fun z => (B z).2.2,hB.snd.snd,?_,A.gradient hJ ht dim hp hn ho hB hl⟩
  have hlabels := local_labels hJ ht hc hi (A.local_left hl)
  have hzero := A.local_right hJ ht hp hB h₀ hr
  filter_upwards [hlabels,hzero] with z hz hz' hu
  refine ⟨hz' hu,?_⟩
  rintro ⟨i,hi⟩
  have he := hz i hi
  rw [hi,Prod.mk.eta] at he
  rw [he]

end LocalChart

/-- Transfer continuity from a material chart to space and time. -/
theorem LocalChart.continuous_uncurry (A : LocalChart J P N y n) {Q : ℝ → Y → E}
    (hc : ContDiffAt ℝ ∞ (pull A.p Q) (t,0)) :
    ContinuousAt (Function.uncurry Q) (t,y) := by
  let g := fun z : ℝ × Y => (z.1,A.p.symm z.2)
  have hg : ContinuousAt g (t,y) :=
    continuousAt_fst.prodMk ((A.p.symm.continuousAt A.mem_target).comp continuousAt_snd)
  have hp : ContinuousAt (pull A.p Q) (g (t,y)) := by
    simpa [g,A.symm_center] using hc.continuousAt
  apply (hp.comp hg).congr
  have htgt : ∀ᶠ z : ℝ × Y in 𝓝 (t,y), z.2 ∈ A.p.target :=
    continuousAt_snd.eventually (A.p.open_target.eventually_mem A.mem_target)
  filter_upwards [htgt] with z hz
  simp [pull,g,A.p.right_inv hz,Function.uncurry]

theorem material_continuity (hJ : IsOpen J) (c : ∀ y, Nonempty (LocalChart J P N y n)) :
    ContinuousOn (Function.uncurry P) (J ×ˢ univ) ∧
    ContinuousOn (Function.uncurry N) (J ×ˢ univ) ∧
    ∀ t ∈ J, ∀ i, DifferentiableAt ℝ (fun s => N s i) t := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨s,i⟩ hs
    obtain ⟨A⟩ := c i
    exact (A.continuous_uncurry (A.smoothX hJ hs.1 A.zero).self_of_nhds).continuousWithinAt
  · rintro ⟨s,i⟩ hs
    obtain ⟨A⟩ := c i
    exact (A.continuous_uncurry (A.smoothN hJ hs.1 A.zero).self_of_nhds).continuousWithinAt
  · intro s hs i
    obtain ⟨A⟩ := c i
    have hh := (A.smoothN hJ hs A.zero).diff.comp (f := fun r => (r,0)) s
      (differentiableAt_id.prodMk (differentiableAt_const _))
    simpa [pull,Function.comp_def,A.center] using hh

/-- Smooth embedded material charts give all the defining functions
required in the polar graph construction. -/
theorem definedAt_of_charts [FiniteDimensional ℝ E] [CompactSpace Y]
    (dim : Module.finrank ℝ E = n+2) (hJ : IsOpen J)
    (c : ∀ y, Nonempty (LocalChart J P N y n))
    (hp : ∀ t ∈ J, ∀ i, ‖P t i‖ = 1) (hn : ∀ t ∈ J, ∀ i, ‖N t i‖ = 1)
    (ho : ∀ t ∈ J, ∀ i, ⟪P t i,N t i⟫ = 0)
    (hi : ∀ t ∈ J, Function.Injective (P t)) :
    ∀ t ∈ J, ∀ i, DefinedAt P N t i := by
  intro t ht i
  obtain ⟨A⟩ := c i
  exact A.definedAt hJ ht dim hp (hn _ ht i) (ho _ ht i)
    (material_continuity hJ c).1 (hi _ ht)

end AncientSphere.Bundle
