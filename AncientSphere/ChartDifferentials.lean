module

public import AncientSphere.LocalChart
public import AncientSphere.OperatorTrace

/-!
# The differential of the inward unit normal

The derivatives of the immersion and its sphere normal take values in
the same tangent plane. Symmetry of the second differential of the
immersion gives self-adjointness of the shape operator.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {P N : ℝ → Y → E} {t : ℝ} {z : D n} {y : Y} {J : Set ℝ}

namespace LocalChart

open Variation

private lemma unit_d {X : Bundle.D n → E} (h : DifferentiableAt ℝ X z)
    (hu : ∀ q, ‖X q‖ = 1) (u : Bundle.D n) : ⟪Variation.D u X z,X z⟫ = 0 := by
  have he : (fun q => ⟪X q,X q⟫) = fun _ => (1:ℝ) :=
    funext fun q => inner_self_one (hu q)
  have hh := d_inner u h h
  rw [he,real_inner_comm (Variation.D u X z)] at hh
  have h0 : Variation.D u (fun _ => (1:ℝ)) z = 0 := by simp [Variation.D]
  linarith

variable (A : LocalChart J P N y n) (hJ : IsOpen J)
include hJ

theorem position_tangent (ht : t ∈ J) (hz : z ∈ A.p.source)
    (hp : ∀ x, ‖P t x‖ = 1) (u : Bundle.D n) :
    jacobian P A.p t z u ∈ tangentPlane (P t (A.p z)) (N t (A.p z)) := by
  exact mem_tangentPlane.mpr ⟨unit_d ((A.sliceX hJ ht hz).differentiableAt (by simp))
    (fun q => hp _) u,A.tangent t ht z hz u⟩

theorem normal_tangent (ht : t ∈ J) (hz : z ∈ A.p.source)
    (hn : ∀ x, ‖N t x‖ = 1) (ho : ∀ x, ⟪P t x,N t x⟫ = 0) (u : Bundle.D n) :
    jacobian N A.p t z u ∈ tangentPlane (P t (A.p z)) (N t (A.p z)) := by
  have hX := (A.sliceX hJ ht hz).differentiableAt (by simp)
  have hN := (A.sliceN hJ ht hz).differentiableAt (by simp)
  refine mem_tangentPlane.mpr ⟨?_,(real_inner_comm _ _).trans (unit_d hN (fun q => hn _) u)⟩
  have hh := d_inner u hN hX
  have he : (fun q => ⟪(N t ∘ A.p) q,(P t ∘ A.p) q⟫) = fun _ => (0:ℝ) :=
    funext fun q => (real_inner_comm _ _).trans (ho _)
  rw [he] at hh
  have h0 : Variation.D u (fun _ => (0:ℝ)) z = 0 := by simp [Variation.D]
  rw [h0] at hh
  change 0 = ⟪jacobian N A.p t z u,P t (A.p z)⟫ + ⟪N t (A.p z),jacobian P A.p t z u⟫ at hh
  rw [A.tangent _ ht _ hz,add_zero] at hh
  exact hh.symm

theorem symmetric (ht : t ∈ J) (hz : z ∈ A.p.source) (u v : Bundle.D n) :
    ⟪jacobian N A.p t z u,jacobian P A.p t z v⟫ =
    ⟪jacobian P A.p t z u,jacobian N A.p t z v⟫ := by
  let X := P t ∘ A.p
  let M := N t ∘ A.p
  have hX : Variation.Smooth X z :=
    (A.p.open_source.eventually_mem hz).mono fun _ hz' => A.sliceX hJ ht hz'
  have hN : DifferentiableAt ℝ M z := (A.sliceN hJ ht hz).differentiableAt (by simp)
  have aux (a b : Bundle.D n) :
      ⟪Variation.D a M z,Variation.D b X z⟫ + ⟪M z,Variation.D a (Variation.D b X) z⟫ = 0 := by
    rw [← Variation.d_inner a hN (hX.d b).diff]
    have hh : (fun q => ⟪M q,Variation.D b X q⟫) =ᶠ[𝓝 z] fun _ => (0:ℝ) :=
      (A.p.open_source.eventually_mem hz).mono fun q hq => A.tangent _ ht _ hq b
    rw [Variation.D_congr _ hh]
    simp [Variation.D]
  have hh := aux u v
  rw [(hX.perm u v).eq_of_nhds] at hh
  change ⟪Variation.D u M z,Variation.D v X z⟫ = ⟪Variation.D u X z,Variation.D v M z⟫
  rw [real_inner_comm (Variation.D v M z)]
  linarith [aux v u]

/-- The eigenvectors of the shape operator give a principal frame,
ordered by increasing curvature. -/
theorem frame_exists [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = n+2)
    (ht : t ∈ J) (hz : z ∈ A.p.source)
    (hp : ∀ x, ‖P t x‖ = 1) (hn : ∀ x, ‖N t x‖ = 1) (ho : ∀ x, ⟪P t x,N t x⟫ = 0) :
    ∃ (k : Fin n → ℝ) (u : Fin n → Bundle.D n), Monotone k ∧
      TangentFrame (P t (A.p z)) (N t (A.p z)) (jacobian P A.p t z ∘ u) ∧
      ∀ i, jacobian N A.p t z (u i) = -k i • jacobian P A.p t z (u i) := by
  let T := tangentPlane (P t (A.p z)) (N t (A.p z))
  have hd : Module.finrank ℝ T = n := by
    have hh := finrank_tangentPlane (hp (A.p z)) (x := N t (A.p z))
      ⟨hn _,(real_inner_comm _ _).trans (ho _)⟩
    unfold T
    omega
  let U := jacobian P A.p t z
  let L := jacobian N A.p t z
  let B : Bundle.D n →ₗ[ℝ] T := U.toLinearMap.codRestrict T (A.position_tangent hJ ht hz hp)
  let W : Bundle.D n →ₗ[ℝ] T := L.toLinearMap.codRestrict T (A.normal_tangent hJ ht hz hn ho)
  have hi : Function.Injective B := fun _ _ he =>
    A.regular _ ht _ hz (congrArg Subtype.val he)
  have hb : Function.Bijective B := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B)
      (by simp [Bundle.D,hd])).mp hi⟩
  let e := LinearEquiv.ofBijective B hb
  let S : T →ₗ[ℝ] T := -(W.comp e.symm.toLinearMap)
  have hS : S.IsSymmetric := by
    intro a b
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    change ⟪-(W (e.symm (e u))),e v⟫ = ⟪e u,-(W (e.symm (e v)))⟫
    rw [e.symm_apply_apply,e.symm_apply_apply,inner_neg_left,inner_neg_right]
    exact congrArg Neg.neg (A.symmetric hJ ht hz u v)
  let k := fun i : Fin n => hS.eigenvalues hd i.rev
  let C := (hS.eigenvectorBasis hd).reindex Fin.revPerm
  let u := fun i => e.symm (C i)
  have hu : U ∘ u = fun i => (C i : E) :=
    funext fun _ => congrArg Subtype.val (e.apply_symm_apply _)
  have hm : Monotone k := fun _ _ hij => hS.eigenvalues_antitone hd (Fin.rev_le_rev.mpr hij)
  refine ⟨k,u,hm,?_,?_⟩
  · change TangentFrame _ _ (U ∘ u)
    rw [hu]
    exact Graph.frame_of_basis C
  · intro i
    have he : S (C i) = k i • C i := by
      simp only [C,k,OrthonormalBasis.reindex_apply,Fin.revPerm_symm,Fin.revPerm_apply]
      exact hS.apply_eigenvectorBasis hd i.rev
    have h : -L (u i) = k i • (C i : E) := congrArg Subtype.val he
    change L (u i) = -k i • (U ∘ u) i
    rw [hu,neg_smul]
    exact neg_eq_iff_eq_neg.mp h

end LocalChart
end AncientSphere.Bundle
