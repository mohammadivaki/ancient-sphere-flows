module

public import AncientSphere.Evolution

/-!
# Evolution of the full shape operator in a principal frame

For equation (2.1) the geodesic coordinate vectors are principal only at
the point under consideration. In particular, the mixed derivatives
of the second fundamental form need not vanish. We retain the derivatives
of the Christoffel symbols when taking two spatial derivatives.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Variation

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {W : V → A} {G : A → ℝ} {x : V}

theorem mixed_comp (u v : V) (hG : Smooth G (W x)) (hW : Smooth W x) :
    D u (D v (G ∘ W)) x =
      D (D u W x) (D (D v W x) G) (W x) + D (D u (D v W) x) G (W x) := by
  have he : D v (G ∘ W) =ᶠ[𝓝 x] fun z => fderiv ℝ G (W z) (D v W z) := by
    filter_upwards [hW,hW.diff.continuousAt.eventually hG] with z hw hg
    exact d_comp _ (hg.differentiableAt (by simp)) (hw.differentiableAt (by simp))
  have hd := (hG.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he' : D (D u W x) (D (D v W x) G) (W x) =
      fderiv ℝ (fderiv ℝ G) (W x) (D u W x) (D v W x) := by
    unfold D
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [D_congr _ he,he',add_comm]
  change fderiv ℝ (fun z => (fderiv ℝ G ∘ W) z (D v W z)) x u = _
  rw [fderiv_clm_apply (hd.comp x hW.diff) (hW.d v).diff,fderiv_comp _ hd hW.diff]
  rfl

theorem mixed_entry {ι : Type*} [Fintype ι] {M : V → ι → ℝ} (u v : V) (i : ι)
    (hM : Smooth M x) : D u (D v M) x i = D u (D v (fun z => M z i)) x := by
  rw [d_entry u i (hM.d v)]
  apply D_congr
  filter_upwards [hM] with z hz
  rw [D,D,fderiv_apply (hz.differentiableAt (by simp))]
  rfl

theorem mixed_smul {r : V → ℝ} (u v : V) (hr : Smooth r x) (hW : Smooth W x) :
    D u (D v (fun z => r z • W z)) x =
      D u (D v r) x • W x + D v r x • D u W x +
      (D u r x • D v W x + r x • D u (D v W) x) := by
  have he : D v (fun z => r z • W z) =ᶠ[𝓝 x]
      fun z => D v r z • W z + r z • D v W z := by
    filter_upwards [hr,hW] with z hz hw
    exact d_smul v (hz.differentiableAt (by simp)) (hw.differentiableAt (by simp))
  have da : DifferentiableAt ℝ (fun z => D v r z • W z) x := (hr.d v).diff.smul hW.diff
  have db : DifferentiableAt ℝ (fun z => r z • D v W z) x := hr.diff.smul (hW.d v).diff
  rw [D_congr u he]
  change fderiv ℝ _ _ _ = _
  rw [fderiv_fun_add da db]
  change D u (fun z => D v r z • W z) x + D u (fun z => r z • D v W z) x = _
  rw [d_smul u (hr.d v).diff hW.diff,d_smul u hr.diff (hW.d v).diff]

theorem Smooth.swap_pair (h : Smooth W x) (u v w : V) :
    D u (D v (D w W)) =ᶠ[𝓝 x] D w (D u (D v W)) :=
  (D_congr_eventually u (h.perm v w)).trans ((h.d v).perm u w)

theorem Smooth.swap_four (h : Smooth W x) (u v w : V) :
    D u (D v (D2 w W)) x = D2 w (D u (D v W)) x :=
  (D_congr u (h.perm₂ v w)).trans (((h.d v).perm₂ u w).eq_of_nhds)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : V → E} {n : ℕ}

theorem mixed_inner (u v : V) (hf : Smooth f x) (hg : Smooth g x) :
    D u (D v (fun z => ⟪f z,g z⟫)) x =
      ⟪D u (D v f) x,g x⟫ + ⟪D v f x,D u g x⟫ +
      (⟪D u f x,D v g x⟫ + ⟪f x,D u (D v g) x⟫) := by
  have he : D v (fun z => ⟪f z,g z⟫) =ᶠ[𝓝 x]
      fun z => ⟪D v f z,g z⟫ + ⟪f z,D v g z⟫ := by
    filter_upwards [hf,hg] with z hz hw
    exact d_inner v (hz.differentiableAt (by simp)) (hw.differentiableAt (by simp))
  have da := (hf.d v).diff.inner ℝ hg.diff
  have db := hf.diff.inner ℝ (hg.d v).diff
  rw [D_congr u he]
  change fderiv ℝ _ _ _ = _
  rw [fderiv_fun_add da db]
  change D u (fun z => ⟪D v f z,g z⟫) x + D u (fun z => ⟪f z,D v g z⟫) x = _
  rw [d_inner u (hf.d v).diff hg.diff,d_inner u hf.diff (hg.d v).diff]


theorem mixed_const (u v x : V) (c : ℝ) : D u (D v (fun _ => c)) x = 0 := by
  have hh : D v (fun _ : V => c) = fun _ => 0 := by ext; simp [D]
  rw [hh]; simp [D]

/-- Christoffel symbols with the last index lowered. -/
def christoffel (X : V → E) (v : Fin n → V) (l i j : Fin n) (z : V) : ℝ :=
  ⟪D (v l) (D (v i) X) z,D (v j) X z⟫

/-- At the centre of geodesic normal coordinates the two covariant
derivatives of the second fundamental form involve the derivatives
of the Christoffel symbols in both slots. Raising the last index
commutes with covariant differentiation. -/
def covariantSecond (X N : V → E) (x : V) (v : Fin n → V) (k : Fin n → ℝ)
    (l i j : Fin n) : ℝ :=
  D2 (v l) (forms X N v) x (true,i,j) -
    k j * D (v l) (christoffel X v l i j) x -
    k i * D (v l) (christoffel X v l j i) x

variable {X N : V → E} {T : V} {v : Fin n → V} {f : V → ℝ} {k : Fin n → ℝ}
    {h : Fin n → V → ℝ} {a : Fin n → ℝ} {S : Forms n → ℝ}

namespace Frame

variable (H : Frame X N x T v f k h)
include H

theorem normal_mixed {i j : Fin n} (hne : i ≠ j) :
    ⟪D (v i) (D (v j) N) x,N x⟫ = 0 := by
  have h0 := D_congr (v i) (D_congr_eventually (v j)
      (show (fun z => ⟪N z,N z⟫) =ᶠ[𝓝 x] fun _ => 1 from H.normal))
  rw [mixed_inner _ _ H.smoothN H.smoothN,mixed_const,
    real_inner_comm (D (v i) (D (v j) N) x) (N x)] at h0
  simp only [H.weingarten,real_inner_smul_left,real_inner_smul_right,
    H.orthogonal,ite_eq_right hne,ite_eq_right hne.symm] at h0
  linarith

theorem radial_mixed {i j : Fin n} (hne : i ≠ j) :
    ⟪D (v i) (D (v j) N) x,X x⟫ = 0 := by
  have h0 := D_congr (v i) (D_congr_eventually (v j)
      (show (fun z => ⟪N z,X z⟫) =ᶠ[𝓝 x] fun _ => 0 from H.radial))
  rw [mixed_inner _ _ H.smoothN H.smoothX,mixed_const,H.gauss,ite_eq_right hne.symm,
    inner_zero_right] at h0
  simp only [H.weingarten,real_inner_smul_left,H.orthogonal,ite_eq_right hne,ite_eq_right hne.symm] at h0
  linarith

theorem metric_time_off {i j : Fin n} (hne : i ≠ j) :
    D T (forms X N v) x (false,i,j) = 0 := by
  have hvel (l) : D T (D (v l) X) x = D (v l) f x • N x + f x • D (v l) N x := by
    rw [(H.smoothX.perm _ _).eq_of_nhds,
      D_congr (v l) (show D T X =ᶠ[𝓝 x] fun z => f z • N z from H.velocity)]
    exact d_smul _ H.smoothF.diff H.smoothN.diff
  rw [d_entry _ _ H.smooth_forms]
  change D T (fun z => ⟪D (v i) X z,D (v j) X z⟫) x = 0
  rw [d_inner _ (H.smoothX.d _).diff (H.smoothX.d _).diff,hvel,hvel,
    inner_add_left,inner_add_right]
  simp only [H.weingarten,real_inner_smul_left,real_inner_smul_right,H.orthogonal,ite_eq_right hne,
    real_inner_comm (D (v j) X x) (N x),H.tangent,mul_zero,add_zero]

theorem form_time_off {i j : Fin n} (hne : i ≠ j) :
    D T (forms X N v) x (true,i,j) = D (v i) (D (v j) f) x := by
  have hvel : D T (D (v i) (D (v j) X)) x =
      D (v i) (D (v j) (fun z => f z • N z)) x := by
    rw [← (H.smoothX.swap_pair _ _ _).eq_of_nhds]
    exact D_congr _ (D_congr_eventually _
      (show D T X =ᶠ[𝓝 x] fun z => f z • N z from H.velocity))
  rw [d_entry _ _ H.smooth_forms]
  change D T (fun z => ⟪N z,D (v i) (D (v j) X) z⟫) x = _
  rw [d_inner _ H.smoothN.diff ((H.smoothX.d _).d _).diff,hvel,H.gauss,ite_eq_right hne.symm,
    inner_zero_right,mixed_smul _ _ H.smoothF H.smoothN]
  simp only [inner_add_right,real_inner_smul_right,H.normal.self_of_nhds,
    real_inner_comm (D (v i) (D (v j) N) x) (N x),H.normal_mixed hne,
    real_inner_comm (D (v i) N x) (N x),real_inner_comm (D (v j) N x) (N x),
    H.unit_deriv,mul_zero,mul_one,add_zero,zero_add]

theorem gauss_cross {i j : Fin n} (hne : i ≠ j) (l : Fin n) :
    ⟪D (v l) (D (v i) X) x,D (v l) (D (v j) X) x⟫ = 0 := by
  rw [H.gauss,H.gauss]
  split_ifs with hi hj
  · exact (hne (hi.trans hj.symm)).elim
  all_goals simp

theorem christoffel_off {i j : Fin n} (hne : i ≠ j) (l : Fin n) :
    D (v l) (christoffel X v l i j) x = ⟪D (v j) X x,D2 (v l) (D (v i) X) x⟫ := by
  unfold christoffel
  rw [d_inner _ ((H.smoothX.d _).d _).diff (H.smoothX.d _).diff,
    H.gauss_cross hne,add_zero,real_inner_comm]


theorem mixed_metric {i j : Fin n} (hne : i ≠ j) (l : Fin n) :
    D (v i) (D (v j) (forms X N v)) x (false,l,l) =
      2 * ⟪D (v l) X x,D (v l) (D (v i) (D (v j) X)) x⟫ := by
  rw [mixed_entry _ _ _ H.smooth_forms]
  change D (v i) (D (v j) (fun z => ⟪D (v l) X z,D (v l) X z⟫)) x = _
  rw [mixed_inner _ _ (H.smoothX.d _) (H.smoothX.d _),
    (H.smoothX.swap_pair _ _ _).eq_of_nhds,
    (H.smoothX.perm (v i) (v l)).eq_of_nhds,(H.smoothX.perm (v j) (v l)).eq_of_nhds,
    H.gauss_cross hne,H.gauss_cross hne.symm,real_inner_comm (D (v l) X x)]
  ring

theorem mixed_form {i j : Fin n} (hne : i ≠ j) (l : Fin n) :
    D (v i) (D (v j) (forms X N v)) x (true,l,l) =
      -k j * ⟪D (v j) X x,D2 (v l) (D (v i) X) x⟫ -
       k i * ⟪D (v i) X x,D2 (v l) (D (v j) X) x⟫ +
       ⟪N x,D2 (v l) (D (v i) (D (v j) X)) x⟫ := by
  rw [mixed_entry _ _ _ H.smooth_forms]
  change D (v i) (D (v j) (fun z => ⟪N z,D2 (v l) X z⟫)) x = _
  have hs : Smooth (D2 (v l) X) x := (H.smoothX.d _).d _
  rw [mixed_inner _ _ H.smoothN hs,H.smoothX.swap_four,
    (H.smoothX.perm₂ (v i) (v l)).eq_of_nhds,(H.smoothX.perm₂ (v j) (v l)).eq_of_nhds,
    H.acceleration,inner_add_right,inner_neg_right,real_inner_smul_right,
    H.normal_mixed hne,H.radial_mixed hne,H.weingarten,H.weingarten,
    real_inner_smul_left,real_inner_smul_left]
  ring

theorem second_form_off {i j : Fin n} (hne : i ≠ j) (l : Fin n) :
    D2 (v l) (forms X N v) x (true,i,j) =
      -2 * k l * ⟪D (v l) X x,D (v l) (D (v i) (D (v j) X)) x⟫ +
       ⟪N x,D2 (v l) (D (v i) (D (v j) X)) x⟫ := by
  rw [d2_entry _ _ H.smooth_forms]
  change D2 (v l) (fun z => ⟪N z,D (v i) (D (v j) X) z⟫) x = _
  rw [d2_inner _ H.smoothN ((H.smoothX.d _).d _),H.gauss,ite_eq_right hne.symm,
    inner_zero_right,H.weingarten,real_inner_smul_left]
  ring

/-- Spatial commutation in an off-diagonal entry. For distinct i and j
the two curvature terms from the Gauss equation vanish. -/
theorem commutation_off {i j : Fin n} (hne : i ≠ j) (l : Fin n) :
    D (v i) (D (v j) (forms X N v)) x (true,l,l) -
      k l * D (v i) (D (v j) (forms X N v)) x (false,l,l) =
      covariantSecond X N x v k l i j := by
  rw [H.mixed_form hne,H.mixed_metric hne,covariantSecond,H.second_form_off hne,
    H.christoffel_off hne,H.christoffel_off hne.symm]
  ring

theorem christoffel_diag (l i : Fin n) :
    D2 (v l) (forms X N v) x (false,i,i) = 2 * D (v l) (christoffel X v l i i) x := by
  rw [d2_entry _ _ H.smooth_forms]
  change D2 (v l) (fun z => ⟪D (v i) X z,D (v i) X z⟫) x = _
  unfold christoffel
  rw [d2_inner _ (H.smoothX.d _) (H.smoothX.d _),
    d_inner _ ((H.smoothX.d _).d _).diff (H.smoothX.d _).diff,
    real_inner_comm (D2 (v l) (D (v i) X) x) (D (v i) X x)]
  unfold D2
  ring

theorem covariant_diag (l i : Fin n) :
    covariantSecond X N x v k l i i = D2 (v l) (h i) x := by
  rw [covariantSecond,← H.diagonal_spatial,H.christoffel_diag]
  ring

end Frame


open scoped Matrix.Norms.Operator

/-- Select the second fundamental form for true and the metric for false. -/
def matrixOf (b : Bool) : Forms n →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun U => Matrix.of fun i j => U (b,i,j)
    map_add' := by intros; ext; rfl
    map_smul' := by intros; ext; rfl
  }

def matrixEntry (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun U => U i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }

/-- The mixed components of the Weingarten operator in a moving basis.
We raise the second index with the inverse of the induced metric. -/
def shape (X N : V → E) (v : Fin n → V) (z : V) : Matrix (Fin n) (Fin n) ℝ :=
  matrixOf true (forms X N v z) * (matrixOf false (forms X N v z))⁻¹

theorem D_linear {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (u : V) (L : A →L[ℝ] B) (hW : DifferentiableAt ℝ W x) :
    D u (L ∘ W) x = L (D u W x) := by
  rw [D,fderiv_comp _ L.differentiableAt hW,L.fderiv]
  rfl

theorem D_mul_inverse {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
    {p q : V → R} (u : V) (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) (h1 : q x = 1) :
    D u (fun z => p z * Ring.inverse (q z)) x = D u p x - p x * D u q x := by
  have hh : IsUnit (q x) := by rw [h1]; exact isUnit_one
  have hi : D u (fun z => Ring.inverse (q z)) x = - D u q x := by
    change D u (Ring.inverse ∘ q) x = _
    rw [D,fderiv_comp _ (differentiableAt_inverse hh) hq,h1]
    have he := fderiv_inverse (𝕜 := ℝ) (1 : Rˣ)
    simp only [Units.val_one,inv_one] at he
    rw [he]
    simp [ContinuousLinearMap.mulLeftRight_apply,D]
  rw [D,fderiv_fun_mul' hp (hq.inverse hh)]
  change p x * D u (fun z => Ring.inverse (q z)) x + D u p x * Ring.inverse (q x) = _
  rw [hi,h1]
  simp [sub_eq_add_neg,add_comm]

namespace Frame

variable (H : Frame X N x T v f k h)
include H

theorem metric_unit : matrixOf false (forms X N v x) = 1 := by
  ext i j
  change ⟪D (v i) X x,D (v j) X x⟫ = _
  rw [H.orthogonal,Matrix.one_apply]

theorem form_diag : matrixOf true (forms X N v x) = Matrix.diagonal k := by
  ext i j
  change ⟪N x,D (v i) (D (v j) X) x⟫ = _
  by_cases hij : i = j
  · subst j
    change ⟪N x,D2 (v i) X x⟫ = _
    rw [(H.rayleigh i).self_of_nhds,H.principal,H.norm_tangent,
      Matrix.diagonal_apply_eq,mul_one]
  rw [H.gauss,ite_eq_right (Ne.symm hij),inner_zero_right,Matrix.diagonal_apply_ne _ hij]

theorem raised_derivative (u : V) (i j : Fin n) :
    D u (fun z => shape X N v z i j) x =
      D u (forms X N v) x (true,i,j) - k i * D u (forms X N v) x (false,i,j) := by
  let p := matrixOf true ∘ forms X N v
  let q := matrixOf false ∘ forms X N v
  have hp : DifferentiableAt ℝ p x :=
    (matrixOf true).differentiableAt.comp x H.smooth_forms.diff
  have hq : DifferentiableAt ℝ q x :=
    (matrixOf false).differentiableAt.comp x H.smooth_forms.diff
  have h1 : q x = 1 := H.metric_unit
  have hu : IsUnit (q x) := by rw [h1]; exact isUnit_one
  have he : shape X N v = fun z => p z * Ring.inverse (q z) := by
    funext z
    exact congrArg (p z * ·) (Matrix.nonsing_inv_eq_ringInverse (q z))
  change D u (matrixEntry i j ∘ shape X N v) x = _
  have he' : DifferentiableAt ℝ (fun z => p z * Ring.inverse (q z)) x := hp.mul (hq.inverse hu)
  rw [he]
  refine (D_linear u (matrixEntry i j) he').trans ?_
  rw [D_mul_inverse u hp hq h1]
  unfold p q
  erw [D_linear u (matrixOf true) H.smooth_forms.diff,D_linear u (matrixOf false) H.smooth_forms.diff,
    Function.comp_apply,H.form_diag]
  change (matrixOf true (D u (forms X N v) x) - Matrix.diagonal k * matrixOf false (D u (forms X N v) x)) i j = _
  rw [Matrix.sub_apply,Matrix.diagonal_mul]
  rfl

end Frame


/-- The spatial second order operator applied to the Weingarten operator,
in geodesic normal coordinates at a principal frame. -/
def tensorBox (X N : V → E) (x : V) (v : Fin n → V) (k a : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  ∑ l, a l * covariantSecond X N x v k l i j

/-- The bilinear term from the second derivative of the speed.
The metric components in both argument vectors vanish by
`Frame.metric_spatial`. -/
def mixedTerm (X N : V → E) (x : V) (v : Fin n → V) (S : Forms n → ℝ)
    (i j : Fin n) : ℝ :=
  D (D (v i) (forms X N v) x) (D (D (v j) (forms X N v) x) S) (forms X N v x)

variable (H : Frame X N x T v f k h) (L : Spectral X N x v f k a S)
include H L

theorem speed_hessian_off {i j : Fin n} (hne : i ≠ j) :
    D (v i) (D (v j) f) x = mixedTerm X N x v S i j + tensorBox X N x v k a i j := by
  rw [D_congr _ (D_congr_eventually _ L.represent),mixed_comp _ _ L.smooth H.smooth_forms,
    L.linearization]
  simp only [mixedTerm,tensorBox,H.commutation_off hne]

/-- Lemma 2.1, equation (2.1), in all components of the Weingarten operator
at a principal orthonormal frame. -/
theorem eq_2_1_tensor (i j : Fin n) :
    D T (fun z => shape X N v z i j) x =
      tensorBox X N x v k a i j + (∑ l, a l * k l ^ 2) * (if i = j then k i else 0) -
      ((∑ l, a l * k l) - f x) * (if i = j then k i ^ 2 else 0) + mixedTerm X N x v S i j +
      (f x + ∑ l, a l * k l) * (if i = j then 1 else 0) -
      (∑ l, a l) * (if i = j then k i else 0) := by
  rw [H.raised_derivative]
  by_cases hij : i = j
  · subst j
    rw [H.diagonal_time,eq_2_1 H L]
    simp only [ite_true,mul_one,tensorBox,H.covariant_diag]
    rfl
  rw [H.form_time_off hij,H.metric_time_off hij,speed_hessian_off H L hij]
  simp only [ite_eq_right hij,mul_zero,sub_zero,zero_add,add_comm]

end AncientSphere.Variation

