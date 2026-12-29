module

public import Mathlib

/-!
# Normal variation and spatial commutation in a principal frame

For Lemma 2.1 the time variable and the local coordinates are treated
together. The ambient space of the unit sphere is a real inner product
space. Directional derivatives are ordinary derivatives in a chart.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Variation

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V → E} {x : V}

def Smooth (f : V → E) (x : V) : Prop := ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z

def D (v : V) (f : V → E) (x : V) := fderiv ℝ f x v

abbrev D2 (v : V) (f : V → E) := D v (D v f)

theorem Smooth.diff (h : Smooth f x) : DifferentiableAt ℝ f x :=
  h.self_of_nhds.differentiableAt (by simp)

theorem Smooth.d (h : Smooth f x) (v : V) : Smooth (D v f) x := by
  filter_upwards [h] with z hz
  exact (hz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem D_congr (v : V) (he : f =ᶠ[𝓝 x] g) : D v f x = D v g x := by
  rw [D,D,he.fderiv_eq]

theorem D_congr_eventually (v : V) (he : f =ᶠ[𝓝 x] g) : D v f =ᶠ[𝓝 x] D v g :=
  he.eventuallyEq_nhds.mono fun _ hz => D_congr v hz

theorem D2_congr (v : V) (he : f =ᶠ[𝓝 x] g) : D2 v f x = D2 v g x :=
  D_congr v (D_congr_eventually v he)

theorem Smooth.perm (h : Smooth f x) (u v : V) :
    D u (D v f) =ᶠ[𝓝 x] D v (D u f) := by
  filter_upwards [h] with z hz
  have hd := (hz.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he (v w : V) : D v (D w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
    unfold D
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [he,he,hz.isSymmSndFDerivAt (by simp) u v]

theorem Smooth.perm₂ (h : Smooth f x) (u v : V) :
    D u (D2 v f) =ᶠ[𝓝 x] D2 v (D u f) :=
  ((h.d v).perm u v).trans (D_congr_eventually v (h.perm u v))

theorem Smooth.perm₂₂ (h : Smooth f x) (u v : V) :
    D2 u (D2 v f) x = D2 v (D2 u f) x := by
  exact (D_congr u (h.perm₂ u v)).trans (((h.d u).perm₂ u v).eq_of_nhds)

theorem d_smul {r : V → ℝ} (v : V) (hr : DifferentiableAt ℝ r x)
    (hf : DifferentiableAt ℝ f x) :
    D v (fun z => r z • f z) x = D v r x • f x + r x • D v f x := by
  unfold D
  rw [fderiv_fun_smul hr hf,add_comm]
  rfl

theorem d2_smul {r : V → ℝ} (v : V) (hr : Smooth r x) (hf : Smooth f x) :
    D2 v (fun z => r z • f z) x = D2 v r x • f x +
      (2 * D v r x) • D v f x + r x • D2 v f x := by
  have he : D v (fun z => r z • f z) =ᶠ[𝓝 x]
      fun z => D v r z • f z + r z • D v f z := by
    filter_upwards [hr,hf] with z hz hw
    exact d_smul v (hz.differentiableAt (by simp)) (hw.differentiableAt (by simp))
  have da : DifferentiableAt ℝ (fun z => D v r z • f z) x := (hr.d v).diff.smul hf.diff
  have db : DifferentiableAt ℝ (fun z => r z • D v f z) x := hr.diff.smul (hf.d v).diff
  rw [D2,D_congr v he]
  change fderiv ℝ _ _ _ = _
  rw [fderiv_fun_add da db]
  change D v (fun z => D v r z • f z) x + D v (fun z => r z • D v f z) x = _
  rw [d_smul v (hr.d v).diff hf.diff,d_smul v hr.diff (hf.d v).diff]
  unfold D2
  module

end AncientSphere.Variation


namespace AncientSphere.Variation

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : V → E} {x : V}

theorem d_inner (v : V) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D v (fun z => ⟪f z,g z⟫) x = ⟪D v f x,g x⟫ + ⟪f x,D v g x⟫ := by
  unfold D
  rw [(hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv,add_comm]
  rfl

theorem d2_inner (v : V) (hf : Smooth f x) (hg : Smooth g x) :
    D2 v (fun z => ⟪f z,g z⟫) x = ⟪D2 v f x,g x⟫ +
      2 * ⟪D v f x,D v g x⟫ + ⟪f x,D2 v g x⟫ := by
  have he : D v (fun z => ⟪f z,g z⟫) =ᶠ[𝓝 x]
      fun z => ⟪D v f z,g z⟫ + ⟪f z,D v g z⟫ := by
    filter_upwards [hf,hg] with z hz hw
    exact d_inner v (hz.differentiableAt (by simp)) (hw.differentiableAt (by simp))
  have da := (hf.d v).diff.inner ℝ hg.diff
  have db := hf.diff.inner ℝ (hg.d v).diff
  rw [D2,D_congr v he]
  change fderiv ℝ _ _ _ = _
  rw [fderiv_fun_add da db]
  change D v (fun z => ⟪D v f z,g z⟫) x + D v (fun z => ⟪f z,D v g z⟫) x = _
  rw [d_inner v (hf.d v).diff hg.diff,d_inner v hf.diff (hg.d v).diff]
  unfold D2
  ring

theorem smooth_inner (hf : Smooth f x) (hg : Smooth g x) :
    Smooth (fun z => ⟪f z,g z⟫) x := by
  filter_upwards [hf,hg] with z hz hw
  exact hz.inner ℝ hw


theorem d2_const (u : V) (x : V) (c : ℝ) : D2 u (fun _ => c) x = 0 := by
  have hh : D u (fun _ : V => c) = fun _ => 0 := by ext; simp [D]
  rw [D2,hh]; simp [D]

variable {n : ℕ}

/-- An immersion in geodesic normal coordinates at x, chosen along its
principal directions. The normal N points inward. Time velocity is
f N. The final field defines the normal curvature of each coordinate line. -/
structure Frame (X N : V → E) (x T : V) (v : Fin n → V)
    (f : V → ℝ) (k : Fin n → ℝ) (h : Fin n → V → ℝ) : Prop where
  smoothX : Smooth X x
  smoothN : Smooth N x
  smoothF : Smooth f x
  smoothH : ∀ i, Smooth (h i) x
  normal : ∀ᶠ z in 𝓝 x, ⟪N z,N z⟫ = 1
  radial : ∀ᶠ z in 𝓝 x, ⟪N z,X z⟫ = 0
  tangent : ∀ i, ⟪D (v i) X x,N x⟫ = 0
  orthogonal : ∀ i j, ⟪D (v i) X x,D (v j) X x⟫ = if i = j then 1 else 0
  sphere : ∀ᶠ z in 𝓝 x, ⟪X z,X z⟫ = 1
  velocity : ∀ᶠ z in 𝓝 x, D T X z = f z • N z
  gauss : ∀ i j, D (v j) (D (v i) X) x =
    if i = j then -X x + k i • N x else 0
  weingarten : ∀ i, D (v i) N x = -k i • D (v i) X x
  rayleigh : ∀ i, ∀ᶠ z in 𝓝 x,
    ⟪N z,D2 (v i) X z⟫ = h i z * ⟪D (v i) X z,D (v i) X z⟫

namespace Frame

variable {X N : V → E} {T : V} {v : Fin n → V} {f : V → ℝ} {k : Fin n → ℝ}
    {h : Fin n → V → ℝ} (H : Frame X N x T v f k h)
include H

theorem acceleration (i : Fin n) : D2 (v i) X x = -X x + k i • N x := by
  simpa only [ite_true] using H.gauss i i

theorem norm_tangent (i : Fin n) : ⟪D (v i) X x,D (v i) X x⟫ = 1 := by
  simpa only [ite_true] using H.orthogonal i i

theorem principal (i : Fin n) : h i x = k i := by
  have hh := (H.rayleigh i).self_of_nhds
  rw [H.acceleration,inner_add_right,inner_neg_right,real_inner_smul_right,
    H.radial.self_of_nhds,H.normal.self_of_nhds,H.norm_tangent] at hh
  linarith

theorem radial_tangent (i : Fin n) : ⟪D (v i) X x,X x⟫ = 0 := by
  have h0 := D_congr (v i) (show (fun z => ⟪X z,X z⟫) =ᶠ[𝓝 x] fun _ => 1 from H.sphere)
  rw [d_inner _ H.smoothX.diff H.smoothX.diff,real_inner_comm (D (v i) X x) (X x)] at h0
  simp [D] at h0 ⊢
  linarith

theorem unit_deriv (u : V) : ⟪D u N x,N x⟫ = 0 := by
  have h0 := D_congr u (show (fun z => ⟪N z,N z⟫) =ᶠ[𝓝 x] fun _ => 1 from H.normal)
  rw [d_inner _ H.smoothN.diff H.smoothN.diff,real_inner_comm (D u N x) (N x)] at h0
  simp [D] at h0 ⊢
  linarith

theorem normal_second (i : Fin n) : ⟪D2 (v i) N x,N x⟫ = -(k i)^2 := by
  have h0 := D2_congr (v i) (show (fun z => ⟪N z,N z⟫) =ᶠ[𝓝 x] fun _ => 1 from H.normal)
  rw [d2_inner _ H.smoothN H.smoothN,real_inner_comm (D2 (v i) N x) (N x),
    H.weingarten,real_inner_smul_left,real_inner_smul_right,H.norm_tangent] at h0
  rw [d2_const] at h0
  linarith

theorem radial_second (i : Fin n) : ⟪D2 (v i) N x,X x⟫ = k i := by
  have h0 := D2_congr (v i) (show (fun z => ⟪N z,X z⟫) =ᶠ[𝓝 x] fun _ => 0 from H.radial)
  rw [d2_inner _ H.smoothN H.smoothX,H.weingarten,real_inner_smul_left,H.norm_tangent,
    H.acceleration,inner_add_right,inner_neg_right,real_inner_smul_right,H.radial.self_of_nhds,
    H.normal.self_of_nhds] at h0
  rw [d2_const] at h0
  linarith


theorem normal_time : ⟪D T N x,X x⟫ = - f x := by
  have hh := D_congr T (show (fun z => ⟪N z,X z⟫) =ᶠ[𝓝 x] fun _ => 0 from H.radial)
  rw [d_inner _ H.smoothN.diff H.smoothX.diff,H.velocity.self_of_nhds,
    real_inner_smul_right,H.normal.self_of_nhds] at hh
  simp [D] at hh ⊢
  linarith

theorem metric_time (i : Fin n) :
    D T (fun z => ⟪D (v i) X z,D (v i) X z⟫) x = -2 * f x * k i := by
  have hvel : D T (D (v i) X) x = D (v i) f x • N x + f x • D (v i) N x := by
    rw [(H.smoothX.perm _ _).eq_of_nhds,
      D_congr (v i) (show D T X =ᶠ[𝓝 x] fun z => f z • N z from H.velocity)]
    exact d_smul _ H.smoothF.diff H.smoothN.diff
  rw [d_inner _ (H.smoothX.d _).diff (H.smoothX.d _).diff,
    real_inner_comm (D T (D (v i) X) x) (D (v i) X x),hvel,H.weingarten,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm (D (v i) X x) (N x),H.tangent,H.norm_tangent]
  ring

/-- Variation of one diagonal component of the second fundamental form. -/
theorem form_time (i : Fin n) :
    D T (fun z => ⟪N z,D2 (v i) X z⟫) x =
      D2 (v i) f x + f x * (1 - k i ^ 2) := by
  have hvel : D T (D2 (v i) X) x = D2 (v i) f x • N x +
      (2 * D (v i) f x) • D (v i) N x + f x • D2 (v i) N x := by
    rw [(H.smoothX.perm₂ _ _).eq_of_nhds,
      D2_congr (v i) (show D T X =ᶠ[𝓝 x] fun z => f z • N z from H.velocity)]
    exact d2_smul _ H.smoothF H.smoothN
  rw [d_inner _ H.smoothN.diff ((H.smoothX.d _).d _).diff,
    hvel,H.gauss i i,ite_eq_left (rfl : i = i),inner_add_right,inner_neg_right,real_inner_smul_right,
    H.normal_time,H.unit_deriv,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,H.normal.self_of_nhds,
    real_inner_comm (D (v i) N x) (N x),H.unit_deriv,
    real_inner_comm (D2 (v i) N x) (N x),H.normal_second]
  ring

/-- Normal variation of the directional Weingarten operator, before
the spatial derivatives are commuted. -/
theorem shape_time (i : Fin n) :
    D T (h i) x = D2 (v i) f x + f x * (1 + k i ^ 2) := by
  let g := fun z => ⟪D (v i) X z,D (v i) X z⟫
  have hg := smooth_inner (H.smoothX.d (v i)) (H.smoothX.d (v i))
  have he : (fun z => ⟪N z,D2 (v i) X z⟫) =ᶠ[𝓝 x] fun z => h i z • g z := H.rayleigh i
  have hh := D_congr T he
  rw [H.form_time,d_smul T (H.smoothH i).diff hg.diff,H.principal] at hh
  rw [H.norm_tangent,H.metric_time,smul_eq_mul,smul_eq_mul] at hh
  linarith


private theorem mixed_time_free {i j : Fin n} (hne : i ≠ j) :
    D2 (v j) (h i) x =
      -k j - k i * k j ^ 2 -
      2*k j * ⟪D (v j) X x,D2 (v i) (D (v j) X) x⟫ -
      2*k i * ⟪D (v i) X x,D2 (v j) (D (v i) X) x⟫ +
      ⟪N x,D2 (v j) (D2 (v i) X) x⟫ := by
  let g := fun z => ⟪D (v i) X z,D (v i) X z⟫
  have hg := smooth_inner (H.smoothX.d (v i)) (H.smoothX.d (v i))
  have he : (fun z => ⟪N z,D2 (v i) X z⟫) =ᶠ[𝓝 x] fun z => h i z • g z := H.rayleigh i
  have hh := D2_congr (v j) he
  have hs : Smooth (D2 (v i) X) x := (H.smoothX.d _).d _
  rw [d2_inner _ H.smoothN hs,d2_smul _ (H.smoothH i) hg,H.principal,H.norm_tangent,
    d_inner _ (H.smoothX.d _).diff (H.smoothX.d _).diff,
    d2_inner _ (H.smoothX.d _) (H.smoothX.d _),
    H.gauss i j,ite_eq_right hne,inner_zero_left,inner_zero_right,inner_zero_left,
    (H.smoothX.perm₂ (v j) (v i)).eq_of_nhds,H.acceleration,H.weingarten,
    inner_add_right,inner_neg_right,real_inner_smul_right,
    H.radial_second,H.normal_second,real_inner_smul_left,
    real_inner_comm (D (v i) X x) (D2 (v j) (D (v i) X) x),
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
  linarith

/-- Spatial commutation in the round unit sphere. The fourth derivatives
of the immersion cancel. The ambient curvature contributes the summand
kᵢ − kⱼ. -/
theorem commutation (i j : Fin n) :
    D2 (v j) (h i) x = D2 (v i) (h j) x + (k i - k j) * (1 + k i * k j) := by
  by_cases hne : i = j
  · simp [hne]
  rw [H.mixed_time_free hne,H.mixed_time_free (Ne.symm hne),
    H.smoothX.perm₂₂ (v j) (v i)]
  ring

end Frame
end AncientSphere.Variation

