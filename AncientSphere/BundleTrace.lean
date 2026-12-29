module

public import AncientSphere.BundlePrincipal

/-!
# Traces of second derivatives in fixed coordinates
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}
    [FiniteDimensional ℝ E] [NeZero n] {A : Patch P N y n}


open Variation (D2 Smooth)

section

variable {J L : D n →L[ℝ] E} {d : Fin n → ℝ} (B : Frame J L d)

theorem Frame.expand_proj (x : E) :
    ∑ i, ⟪x,J (B.u i)⟫ • B.u i = proj J x := by
  have hh : proj J (x - J (proj J x)) = 0 := by
    rw [map_sub,proj_left B.injective,sub_self]
  have he (i) : ⟪x,J (B.u i)⟫ = ⟪J (proj J x),J (B.u i)⟫ :=
    sub_eq_zero.mp (by rw [← inner_sub_left]; exact proj_orthogonal B.injective hh _)
  simp_rw [he,B.expand]

/-- Contraction in an ambient orthonormal basis removes the dependence
on a choice of principal frame. -/
theorem Frame.trace {Z G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (R : D n →L[ℝ] Z) (Q : Z →L[ℝ] Z →L[ℝ] G) :
    ∑ i, Q (R (B.u i)) (R (B.u i)) =
      ∑ a, Q (R (proj J (e a))) (R (proj J (e a))) := by
  let c (a : ι) (i : Fin n) := ⟪e a,J (B.u i)⟫
  have he (i j : Fin n) : ∑ a, c a i * c a j = if i = j then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp B.ortho,← e.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun a _ => congrArg (· * c a j) (real_inner_comm _ _)
  have hh (a) : Q (R (proj J (e a))) (R (proj J (e a))) =
      ∑ i, ∑ j, (c a i * c a j) • Q (R (B.u i)) (R (B.u j)) := by
    have hq (w : Z) : Q (R (proj J (e a))) w =
        ∑ i, c a i • Q (R (B.u i)) w := by
      rw [← ContinuousLinearMap.flip_apply,← B.expand_proj (e a)]
      simp only [map_sum,map_smul,ContinuousLinearMap.flip_apply,c]
    rw [hq,← B.expand_proj (e a)]
    simp only [map_sum,map_smul,Finset.smul_sum,smul_smul,c]
  simp_rw [hh]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,he,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
end

section

variable {U Z G : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : U → Z} {H : Z → G} {x : U}

theorem second (v : U) (hW : Smooth W x) :
    D2 v W x = fderiv ℝ (fderiv ℝ W) x v v := by
  have hd := (hW.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D2 Variation.D
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem second_comp (v : U) (hH : Smooth H (W x)) (hW : Smooth W x) :
    D2 v (H ∘ W) x = D2 (Variation.D v W x) H (W x) + Variation.D (D2 v W x) H (W x) := by
  have he : Variation.D v (H ∘ W) =ᶠ[𝓝 x] fun z => fderiv ℝ H (W z) (Variation.D v W z) := by
    filter_upwards [hW,hW.diff.continuousAt.eventually hH] with z hw hg
    rw [Variation.D,fderiv_comp _ (hg.differentiableAt (by simp)) (hw.differentiableAt (by simp))]
    rfl
  have hd := (hH.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [D2,Variation.D_congr _ he,second _ hH,add_comm]
  change fderiv ℝ (fun z => (fderiv ℝ H ∘ W) z (Variation.D v W z)) x v = _
  rw [fderiv_clm_apply (hd.comp x hW.diff) (hW.d v).diff,fderiv_comp _ hd hW.diff]
  rfl
end

namespace Site
variable (S : Site F K k A t z)

/-- The tangential correction in fixed material coordinates follows by
twice differentiating the inverse coordinate identity. -/
theorem second_β (i : Fin n) :
    D2 (S.v i) S.β (t,0) =
      -proj (jacobian P A.p t z)
        (fderiv ℝ (fderiv ℝ (pull A.p P)) (t,z) (S.v i) (S.v i)) := by
  let u := S.B.u i
  have he : S.g ∘ S.Q.b =ᶠ[𝓝 0] id := S.Q.right
  have hh := Variation.D2_congr u he
  have hz : Smooth S.g (S.Q.b 0) := by rw [S.Q.center]; exact S.smooth_g
  rw [second_comp _ hz S.Q.smooth] at hh
  have hi : D2 u (id : D n → D n) 0 = 0 := by
    unfold D2 Variation.D
    simp
  have hD (v) : Variation.D v S.g z = v := by rw [Variation.D,S.derivative_g]; rfl
  have hd : Variation.D u S.Q.b 0 = u := by rw [Variation.D,S.Q.derivative]; rfl
  rw [S.Q.center,hD,hd,hi] at hh
  have hX : Smooth (P t ∘ A.p) z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds S.hz] with w hw
    exact A.sliceX S.ht hw
  have hb : D2 (S.v i) S.β (t,0) = D2 u S.Q.b 0 := mixed_spatial S.smooth_β u u
  have hY := A.smoothX S.ht S.hz
  have hm : D2 (S.v i) (pull A.p P) (t,z) = D2 u (P t ∘ A.p) z :=
    mixed_spatial hY u u
  rw [hb,← second _ hY,hm]
  rw [g, D2,mixed_linear _ hX] at hh
  exact eq_neg_of_add_eq_zero_right hh
end Site

end AncientSphere.Bundle
