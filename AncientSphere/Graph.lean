module

public import AncientSphere.Speed

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real

/-- Equator perpendicular to e. -/
def equator (e : E) := {x : E | ‖x‖ = 1 ∧ ⟪x,e⟫ = 0}

lemma compact_equator [FiniteDimensional ℝ E] (e : E) : IsCompact (equator e) := by
  have he : equator e = Metric.sphere 0 1 ∩ {x : E | ⟪x,e⟫ = 0} := by
    ext x; simp [equator]
  rw [he]
  exact (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)

namespace Graph

/-- A round unit tangent vector to the equator at x. -/
def direction (e x v : E) : Prop := v ∈ equator e ∧ ⟪x,v⟫ = 0

def arc (x v : E) (s : ℝ) : E := cos s • x + sin s • v

@[simp] lemma arc_zero (x v : E) : arc x v 0 = x := by simp [arc]

lemma arc_mem {x v e : E} (hx : x ∈ equator e) (hv : direction e x v) (s : ℝ) :
    arc x v s ∈ equator e := by
  constructor
  · have hh : ‖arc x v s‖ ^ 2 = 1 := by
      rw [arc,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hv.2,
        norm_smul,norm_smul,hx.1,hv.1.1,Real.norm_eq_abs,Real.norm_eq_abs,
        mul_one,mul_one,sq_abs,sq_abs]
      linarith [sin_sq_add_cos_sq s]
    nlinarith [norm_nonneg (arc x v s)]
  · rw [arc,inner_add_left,real_inner_smul_left,real_inner_smul_left,hx.2,hv.1.2]
    ring

variable {n : ℕ}

/-- The round directional derivatives in (2.4). -/
def along (f : E → ℝ) (x v : E) : ℝ → ℝ := fun z => f (arc x v z)
def grad (f : E → ℝ) (x v : E) := deriv (along f x v) 0
def hess (f : E → ℝ) (x v : E) := deriv (deriv (along f x v)) 0
def normalCurvature (f : E → ℝ) (x : E) (g : ℝ) (v : E) :=
  quotient (f x) g (grad f x v) (hess f x v)

/-- The competing subspaces in the variational definition of eigenvalues. -/
def plane (e x : E) (i : ℕ) (U : Submodule ℝ E) : Prop :=
  Module.finrank ℝ U = i + 1 ∧ ∀ v ∈ U, ⟪v,e⟫ = 0 ∧ ⟪x,v⟫ = 0

/-- Courant–Fischer definition of the principal curvatures, in increasing order. -/
def spectrum (e x : E) (Q : E → ℝ) (k : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (∃ U : Submodule ℝ E, plane e x i.val U ∧ ∀ v ∈ U, ‖v‖ = 1 → Q v ≤ k i) ∧
    ∀ U : Submodule ℝ E, plane e x i.val U → ∃ v ∈ U, ‖v‖ = 1 ∧ k i ≤ Q v

/-- A polar graph of a classical solution on a compact time cylinder. The
time equation is (2.5), with principal curvatures calculated from (2.4). -/
structure Solution (F : (Fin n → ℝ) → ℝ) (e : E) (a b : ℝ) where
  r : ℝ → E → ℝ
  g : ℝ → E → ℝ
  k : ℝ → E → Fin n → ℝ
  radius : ∀ t ∈ Icc a b, ∀ x ∈ equator e, r t x ∈ Ioo (0:ℝ) π
  rc : ContinuousOn (Function.uncurry r) (Icc a b ×ˢ equator e)
  gc : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ equator e)
  kc : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ equator e)
  pole : ‖e‖ = 1
  dimension : Module.finrank ℝ E = n+2
  extension : ∀ t ∈ Icc a b, ∀ x ∈ equator e,
    ∃ R : ℝ × E → ℝ, ContDiffAt ℝ 2 R (t,x) ∧
      ∀ᶠ z in 𝓝 (t,x), z.2 ∈ equator e → r z.1 z.2 = R z
  spatial : ∀ t ∈ Icc a b, ∀ x ∈ equator e, ∀ v, direction e x v →
    (∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ (along (r t) x v) z) ∧
    DifferentiableAt ℝ (deriv (along (r t) x v)) 0
  grad_sq : ∀ t ∈ Icc a b, ∀ x ∈ equator e,
    g t x = ⨆ v : {v // direction e x v}, (grad (r t) x v.val)^2
  g_nonneg : ∀ t ∈ Icc a b, ∀ x ∈ equator e, 0 ≤ g t x
  curv : ∀ t ∈ Icc a b, ∀ x ∈ equator e,
    spectrum e x (normalCurvature (r t) x (g t x)) (k t x)
  convex : ∀ t ∈ Icc a b, ∀ x ∈ equator e, 0 ≤ k t x
  regular : (∀ t ∈ Icc a b, ∀ x ∈ equator e, ∀ i, 0 < k t x i) ∨ ContDiffOn ℝ 1 F (Ici 0)
  pde : ∀ t ∈ Icc a b, ∀ x ∈ equator e,
    HasDerivAt (fun s => r s x) (- F (k t x) * slopeFactor (r t x) (g t x)) t

/-- Second derivative test in the round unit direction. -/
private lemma local_second {f : ℝ → ℝ} (hm : IsLocalMax f 0)
    (hd : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ f z) (h2 : DifferentiableAt ℝ (deriv f) 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! hpos
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < deriv f z ∧ DifferentiableAt ℝ f z ∧ f z ≤ f 0 := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp h2.hasDerivAt).2.eventually
      (lt_mem_nhds hpos),self_mem_nhdsWithin,hd.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝 (0:ℝ), f z ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds]
      with z hz hz' hdif hz0
    rw [slope_def_field, hm.deriv_eq_zero, sub_zero, sub_zero] at hz
    exact ⟨by simpa using (lt_div_iff₀ (show 0 < z from hz')).mp hz,hdif,hz0⟩
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hf : DifferentiableOn ℝ f (Icc 0 c) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hz'
    · exact hd.self_of_nhds.differentiableWithinAt
    · exact (hb' ⟨hz',hz.2.trans_lt hc'⟩).2.1.differentiableWithinAt
  obtain ⟨r,hr,hr'⟩ := exists_deriv_eq_slope f hc hf.continuousOn (hf.mono Ioo_subset_Icc_self)
  have hrp := (hb' (show r ∈ Ioo 0 b from ⟨hr.1,hr.2.trans hc'⟩)).1
  exact hrp.not_ge (hr'.le.trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hb' ⟨hc,hc'⟩).2.2) (sub_nonneg.mpr hc.le)))


variable {F : (Fin n → ℝ) → ℝ} {a b t : ℝ} {e x : E}

/-- Spatial maximum over the equator. -/
def MaxAt (u w : Solution F e a b) (t : ℝ) (x : E) :=
  ∀ᶠ y in 𝓝[equator e] x, u.r t y - w.r t y ≤ u.r t x - w.r t x

lemma MaxAt.jet {u w : Solution F e a b} (h : MaxAt u w t x)
    (ht : t ∈ Icc a b) (hx : x ∈ equator e) {v : E} (hv : direction e x v) :
    grad (u.r t) x v = grad (w.r t) x v ∧ hess (u.r t) x v ≤ hess (w.r t) x v := by
  let f := along (u.r t) x v
  let g := along (w.r t) x v
  obtain ⟨df,d2f⟩ := u.spatial _ ht _ hx v hv
  obtain ⟨dg,d2g⟩ := w.spatial _ ht _ hx v hv
  have ha : Tendsto (arc x v) (𝓝 0) (𝓝[equator e] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (arc_mem hx hv)⟩
    have hc : Continuous (arc x v) := by unfold arc; fun_prop
    simpa using hc.tendsto 0
  have hm : IsLocalMax (f - g) 0 := by
    filter_upwards [ha.eventually h] with z hz
    simpa only [Pi.sub_apply,f,g,along,arc_zero] using hz
  have de : deriv (f - g) =ᶠ[𝓝 0] deriv f - deriv g := by
    filter_upwards [df,dg] with z hz hw
    exact deriv_sub hz hw
  have dd : DifferentiableAt ℝ (deriv (f-g)) 0 := (d2f.sub d2g).congr_of_eventuallyEq de
  have h2 := local_second hm (by
    filter_upwards [df,dg] with z hz hw
    exact hz.sub hw) dd
  rw [de.deriv_eq,deriv_sub d2f d2g] at h2
  exact ⟨sub_eq_zero.mp (de.eq_of_nhds.symm.trans hm.deriv_eq_zero), sub_nonpos.mp h2⟩

lemma MaxAt.grad_eq {u w : Solution F e a b} (h : MaxAt u w t x)
    (ht : t ∈ Icc a b) (hx : x ∈ equator e) : u.g t x = w.g t x := by
  rw [u.grad_sq t ht x hx,w.grad_sq t ht x hx]
  exact iSup_congr fun v => congrArg (· ^ 2) (h.jet ht hx v.property).1

/-- The normal curvature is unchanged on reversing the tangent direction. -/
theorem normalCurvature_neg (f : E → ℝ) (x v : E) (g : ℝ) :
    normalCurvature f x g (-v) = normalCurvature f x g v := by
  have he : along f x (-v) = fun z => along f x v (-z) := by
    funext z
    simp [along,arc]
  have hd : deriv (along f x (-v)) = fun z => -deriv (along f x v) (-z) := by
    funext z
    rw [he,deriv_comp_neg]
  simp [normalCurvature,grad,hess,hd,deriv_comp_neg,quotient,denom]

/-- Every directional normal curvature is nonnegative. Use the minimum
principal curvature in the one-dimensional space generated by v. -/
theorem Solution.normal_nonneg [NeZero n] (u : Solution F e a b)
    (ht : t ∈ Icc a b) (hx : x ∈ equator e) {v : E} (hv : direction e x v) :
    0 ≤ normalCurvature (u.r t) x (u.g t x) v := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv.1.1]; norm_num)
  let U := Submodule.span ℝ ({v} : Set E)
  have hu : plane e x 0 U := by
    refine ⟨finrank_span_singleton hv0,?_⟩
    intro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [real_inner_smul_left,real_inner_smul_right,hv.1.2,hv.2]
  obtain ⟨w,hw,hn,hh⟩ := (u.curv t ht x hx 0).2 U hu
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [norm_smul,hv.1.1,mul_one,Real.norm_eq_abs] at hn
  have hc : c = 1 ∨ c = -1 := (sq_eq_sq_iff_eq_or_eq_neg).mp (by
    rw [← sq_abs,hn])
  rcases hc with rfl|rfl
  · rw [one_smul] at hh
    exact (u.convex _ ht _ hx 0).trans hh
  · rw [neg_one_smul,normalCurvature_neg] at hh
    exact (u.convex _ ht _ hx 0).trans hh

/-- The mixed Rayleigh quotients of the reflected graph. -/
def mixedCurvature (r : E → ℝ) (x : E) (g z : ℝ) (v : E) :=
  mixedH z (r x) g (grad r x v) (hess r x v)

/-- Positive definiteness on the open height segment, as required before
applying the speed at the mixed endomorphism. -/
theorem Solution.admissible [NeZero n] (u : Solution F e a b)
    (ht : t ∈ Icc a b) (hx : x ∈ equator e) (hu : u.r t x ≤ π/2)
    {z : ℝ} (hz : z ∈ Ioo 0 (u.r t x)) {v : E} (hv : direction e x v) :
    0 < mixedCurvature (u.r t) x (u.g t x) z v :=
  mixedH_positive hz.1 hz.2 hu (u.g_nonneg _ ht _ hx) (u.normal_nonneg ht hx hv)

/-- Upper bounds for the mixed Rayleigh quotient on comparison
subspaces. Their infimum is the i-th mixed principal curvature. -/
def upperValues (e x : E) (Q : E → ℝ) (i : ℕ) : Set ℝ :=
  {r | ∃ U : Submodule ℝ E, plane e x i U ∧ ∀ v ∈ U, ‖v‖ = 1 → Q v ≤ r}

end Graph
end AncientSphere
