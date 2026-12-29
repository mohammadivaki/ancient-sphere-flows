module

public import AncientSphere.BundleDirections
public import AncientSphere.TensorEvolution

/-!
# Normal coordinates centred at an arbitrary material point

Orthogonal projection onto the tangent plane gives the required normal
coordinates by the inverse function theorem. In these coordinates
the spatial second derivatives have zero tangential projection at the
chosen point.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}

section inverse
open ContinuousLinearMap

variable [FiniteDimensional ℝ E] {J : D n →L[ℝ] E}

def gram (J : D n →L[ℝ] E) := (adjoint J).comp J
def proj (J : D n →L[ℝ] E) := (gram J).inverse.comp (adjoint J)

theorem gram_invertible (h : Function.Injective J) : (gram J).IsInvertible := by
  have hi : Function.Injective (gram J) := by
    intro u v huv
    apply sub_eq_zero.mp
    let w := u-v
    have hw : gram J w = 0 := by rw [show w = _ from rfl,map_sub,huv,sub_self]
    have hh : ⟪adjoint J (J w),w⟫ = 0 := by
      change ⟪gram J w,w⟫ = 0
      rw [hw,inner_zero_left]
    rw [adjoint_inner_left,inner_self_eq_zero] at hh
    exact h (hh.trans (map_zero J).symm)
  have hs : Function.Surjective (gram J) :=
    LinearMap.injective_iff_surjective (f := (gram J).toLinearMap) |>.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

theorem proj_left (h : Function.Injective J) (w : D n) : proj J (J w) = w :=
  (gram_invertible h).inverse_apply_self w

theorem proj_zero {x : E} (h : ∀ w, ⟪x,J w⟫ = 0) : proj J x = 0 := by
  have hz : adjoint J x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [adjoint_inner_left,h]
  rw [proj,comp_apply,hz,map_zero]

theorem proj_orthogonal (h : Function.Injective J) {x : E} (hx : proj J x = 0) (w : D n) :
    ⟪x,J w⟫ = 0 := by
  have hz : adjoint J x = 0 := by
    have hh : (gram J).inverse (adjoint J x) = 0 := hx
    simpa using (gram_invertible h).inverse_apply_eq.mp hh
  rw [← adjoint_inner_left,hz,inner_zero_left]

end inverse

/-- Smooth local inverse of a map with identity derivative. -/
theorem inverse_local {g : D n → D n} (hg : Variation.Smooth g z)
    (hd : fderiv ℝ g z = ContinuousLinearMap.id ℝ (D n)) (h0 : g z = 0) :
    ∃ b : D n → D n, Variation.Smooth b 0 ∧ b 0 = z ∧
      (∀ᶠ u in 𝓝 0, g (b u) = u) ∧ (∀ᶠ w in 𝓝 z, b (g w) = w) ∧
      fderiv ℝ b 0 = ContinuousLinearMap.id ℝ (D n) := by
  have he : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ (D n) : D n →L[ℝ] D n) z := by
    change HasFDerivAt g (ContinuousLinearMap.id ℝ (D n)) z
    rw [← hd]
    exact hg.diff.hasFDerivAt
  let e := hg.self_of_nhds.toOpenPartialHomeomorph g he (by simp)
  have hz : z ∈ e.source := hg.self_of_nhds.mem_toOpenPartialHomeomorph_source he (by simp)
  have hu : (0:D n) ∈ e.target := h0 ▸ e.map_source hz
  have hb : e.symm 0 = z := by rw [← h0]; exact e.left_inv hz
  have ht : Tendsto e.symm (𝓝 0) (𝓝 z) := hb ▸ (e.symm.continuousAt hu).tendsto
  have hi : (fderiv ℝ g z).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ _,hd.symm⟩
  have hi' := (hg.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt.eventually
    hi.eventually_nhds
  have hc : Variation.Smooth e.symm 0 := by
    filter_upwards [e.open_target.mem_nhds hu,ht.eventually hg,ht.eventually hi'] with w hw hg' he'
    obtain ⟨Q,hQ⟩ := he'
    have hq : HasFDerivAt g (Q : D n →L[ℝ] D n) (e.symm w) := by
      rw [hQ]
      exact (hg'.differentiableAt (by simp)).hasFDerivAt
    exact e.contDiffAt_symm hw hq hg'
  have he' : g ∘ e.symm =ᶠ[𝓝 0] id := (e.open_target.eventually_mem hu).mono fun _ h => e.right_inv h
  refine ⟨e.symm,hc,hb,he',(e.open_source.eventually_mem hz).mono (fun _ h => e.left_inv h),?_⟩
  have hh := he'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hb.symm ▸ hg.diff : DifferentiableAt ℝ g (e.symm 0)) hc.diff,
    hb,hd,fderiv_id] at hh
  exact hh

variable [FiniteDimensional ℝ E] [NeZero n]

/-- At time t the original patch p is reparametrized by the inverse b
of the projection g onto the tangent plane at z. -/
structure Normal (A : Patch P N y n) (t : ℝ) (z : D n) where
  b : D n → D n
  smooth : Variation.Smooth b 0
  center : b 0 = z
  derivative : fderiv ℝ b 0 = ContinuousLinearMap.id ℝ (D n)
  right : ∀ᶠ u in 𝓝 0, proj (jacobian P A.p t z) (P t (A.p (b u))) = u
  left : ∀ᶠ w in 𝓝 z, b (proj (jacobian P A.p t z) (P t (A.p w))) = w

variable (A : Patch P N y n) (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0)

include f hJ in
theorem Patch.coordinates (ht : t < 0) (hz : z ∈ Metric.ball 0 2) :
    Nonempty (Normal A t z) := by
  obtain ⟨B,hB⟩ := A.principal f hJ ht hz
  let L := proj (jacobian P A.p t z)
  let g := L ∘ P t ∘ A.p
  have hs : Variation.Smooth g z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
    exact L.contDiff.contDiffAt.comp q (A.sliceX ht hq)
  have hd : fderiv ℝ g z = ContinuousLinearMap.id ℝ (D n) := by
    rw [show g = _ from rfl, fderiv_comp _ L.differentiableAt
      ((A.sliceX ht hz).differentiableAt (by simp)),L.fderiv]
    exact ContinuousLinearMap.ext fun w => proj_left B.injective w
  have h0 : g z = 0 := by
    apply proj_zero
    intro w
    have hh := congrArg (jacobian P A.p t z) (B.expand w)
    rw [← hh]
    simp only [map_sum,map_smul,inner_sum,real_inner_smul_right]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hB.radial i)
  obtain ⟨b,hb,hb',hr,hl,hd'⟩ := inverse_local hs hd h0
  exact ⟨⟨b,hb,hb',hd',hr,hl⟩⟩


omit [NeZero n] [FiniteDimensional ℝ E] in
theorem mixed_spatial {G : V n → E} {t : ℝ} {w : D n}
    (h : Variation.Smooth G (t,w)) (u v : D n) :
    Variation.D (spatial u) (Variation.D (spatial v) G) (t,w) =
      Variation.D u (Variation.D v (fun z => G (t,z))) w := by
  let l := fun z : D n => (t,z)
  have hl (z) : HasFDerivAt l (ContinuousLinearMap.inr ℝ ℝ (D n)) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id _)
  have he : Variation.D v (fun z => G (t,z)) =ᶠ[𝓝 w] Variation.D (spatial v) G ∘ l := by
    filter_upwards [(hl w).continuousAt.eventually h] with z hz
    change Variation.D v (G ∘ l) z = _
    rw [Variation.D,fderiv_comp _ (hz.differentiableAt (by simp)) (hl z).differentiableAt,(hl z).fderiv]
    rfl
  rw [Variation.D_congr _ he,Variation.D,Variation.D,fderiv_comp _ (h.d _).diff
    (hl w).differentiableAt,(hl w).fderiv]
  rfl

omit [NeZero n] [FiniteDimensional ℝ E] in
theorem d_linear {G : D n → E} {w : D n} (L : E →L[ℝ] D n)
    (h : DifferentiableAt ℝ G w) (u : D n) :
    Variation.D u (L ∘ G) w = L (Variation.D u G w) := by
  rw [Variation.D,fderiv_comp _ L.differentiableAt h,L.fderiv]
  rfl

omit [NeZero n] [FiniteDimensional ℝ E] in
theorem mixed_linear {G : D n → E} {w : D n} (L : E →L[ℝ] D n)
    (h : Variation.Smooth G w) (u v : D n) :
    Variation.D u (Variation.D v (L ∘ G)) w = L (Variation.D u (Variation.D v G) w) := by
  have he : Variation.D v (L ∘ G) =ᶠ[𝓝 w] L ∘ Variation.D v G :=
    h.mono fun _ hz => d_linear L (hz.differentiableAt (by simp)) v
  rw [Variation.D_congr _ he,d_linear _ (h.d _).diff]

namespace Normal

variable {A : Patch P N y n} (Q : Normal A t z)

def map (u : V n) : Y := A.p (Q.b u.2)
def X := pull (A.p ∘ Q.b) P
def M := pull (A.p ∘ Q.b) N
def curv (k : ℝ → Y → Fin n → ℝ) (u : V n) := k u.1 (Q.map u)

omit [NeZero n] in
theorem smoothX (ht : t < 0) (hz : z ∈ Metric.ball 0 2) :
    Variation.Smooth Q.X (t,0) := by
  let g := fun u : V n => (u.1,Q.b u.2)
  have hg : Variation.Smooth g (t,0) := by
    filter_upwards [(continuous_snd.tendsto (t,0)).eventually Q.smooth] with q hq
    exact contDiffAt_fst.prodMk (hq.comp q contDiffAt_snd)
  have hh : Variation.Smooth (pull A.p P) (g (t,0)) := by
    simp only [g,Q.center]
    exact A.smoothX ht hz
  filter_upwards [hg,hg.diff.continuousAt.eventually hh] with q hq h
  exact h.comp q hq

omit [NeZero n] in
theorem smoothM (ht : t < 0) (hz : z ∈ Metric.ball 0 2) :
    Variation.Smooth Q.M (t,0) := by
  let g := fun u : V n => (u.1,Q.b u.2)
  have hg : Variation.Smooth g (t,0) := by
    filter_upwards [(continuous_snd.tendsto (t,0)).eventually Q.smooth] with q hq
    exact contDiffAt_fst.prodMk (hq.comp q contDiffAt_snd)
  have hh : Variation.Smooth (pull A.p N) (g (t,0)) := by
    simp only [g,Q.center]
    exact A.smoothN ht hz
  filter_upwards [hg,hg.diff.continuousAt.eventually hh] with q hq h
  exact h.comp q hq

omit [NeZero n] in
theorem spatial_X (ht : t < 0) (hz : z ∈ Metric.ball 0 2) (u : D n) :
    Variation.D (spatial u) Q.X (t,0) = jacobian P A.p t z u := by
  rw [X,← jacobian_eq (Q.smoothX ht hz).diff,jacobian]
  change fderiv ℝ ((P t ∘ A.p) ∘ Q.b) 0 u = _
  rw [fderiv_comp _ (by rw [Q.center]; exact (A.sliceX ht hz).differentiableAt (by simp))
    Q.smooth.diff,Q.center,Q.derivative]
  rfl

omit [NeZero n] in
theorem spatial_N (ht : t < 0) (hz : z ∈ Metric.ball 0 2) (u : D n) :
    Variation.D (spatial u) Q.M (t,0) = jacobian N A.p t z u := by
  rw [M,← jacobian_eq (Q.smoothM ht hz).diff,jacobian]
  change fderiv ℝ ((N t ∘ A.p) ∘ Q.b) 0 u = _
  rw [fderiv_comp _ (by rw [Q.center]; exact (A.sliceN ht hz).differentiableAt (by simp))
    Q.smooth.diff,Q.center,Q.derivative]
  rfl

omit [NeZero n] in
theorem projection_zero (ht : t < 0) (hz : z ∈ Metric.ball 0 2) (u v : D n) :
    proj (jacobian P A.p t z)
      (Variation.D (spatial u) (Variation.D (spatial v) Q.X) (t,0)) = 0 := by
  let G := fun w => Q.X (t,w)
  let L := proj (jacobian P A.p t z)
  have hs : Variation.Smooth G 0 := by
    have hc : Continuous (fun w : D n => (t,w)) := by fun_prop
    filter_upwards [(hc.tendsto 0).eventually (Q.smoothX ht hz)] with w hw
    exact hw.comp w (f := fun w => (t,w)) (by fun_prop)
  have he : L ∘ G =ᶠ[𝓝 0] id := Q.right
  rw [mixed_spatial (Q.smoothX ht hz) u v,← mixed_linear L hs,
    Variation.D_congr u (Variation.D_congr_eventually v he)]
  have hid : Variation.D v id = fun _ : D n => v := by ext; simp [Variation.D]
  rw [hid]
  simp [Variation.D]

end Normal
end AncientSphere.Bundle

