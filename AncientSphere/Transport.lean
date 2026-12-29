module

public import AncientSphere.Graph

/-!
# Principal curvatures in polar coordinates

The differential of a parametrization takes the space of directions
isomorphically to the tangent space. It therefore takes the competing
planes in the Courant–Fischer characterization bijectively to those at the
image point. Normal curvature is homogeneous of degree zero.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e x p m : E}

def tangentPlane (e x : E) : Submodule ℝ E :=
  (Submodule.span ℝ (range ![e,x]))ᗮ

lemma mem_tangentPlane {v : E} :
    v ∈ tangentPlane e x ↔ ⟪v,e⟫ = 0 ∧ ⟪x,v⟫ = 0 := by
  let W := Submodule.span ℝ (range ![e,x])
  constructor
  · intro hv
    exact ⟨(W.mem_orthogonal' v).mp hv e (Submodule.subset_span ⟨0,rfl⟩),
      (W.mem_orthogonal v).mp hv x (Submodule.subset_span ⟨1,rfl⟩)⟩
  · rintro ⟨he,hx⟩
    have hw : W ≤ (Submodule.span ℝ {v})ᗮ := by
      apply Submodule.span_le.mpr
      rintro z ⟨i,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      fin_cases i
      · exact he
      · exact (real_inner_comm _ _).trans hx
    exact (W.mem_orthogonal' v).mpr fun _ hz =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hw hz)

lemma finrank_tangentPlane [FiniteDimensional ℝ E]
    (he : ‖e‖ = 1) (hx : x ∈ equator e) :
    2 + Module.finrank ℝ (tangentPlane e x) = Module.finrank ℝ E := by
  have hlin : LinearIndependent ℝ ![e,x] := by
    refine linearIndependent_fin2.mpr ⟨?_,?_⟩
    · exact norm_ne_zero_iff.mp (by change ‖x‖ ≠ 0; rw [hx.1]; norm_num)
    · intro a ha
      change a • x = e at ha
      have hh := congrArg (fun z => ⟪z,e⟫) ha
      simp only [real_inner_smul_left,hx.2,real_inner_self_eq_norm_sq,he,one_pow,mul_zero] at hh
      exact zero_ne_one hh
  have h := (Submodule.span ℝ (range ![e,x])).finrank_add_finrank_orthogonal
  rwa [finrank_span_eq_card hlin, Fintype.card_fin] at h

private lemma finrank_tangent_image (A : E →ₗ[ℝ] E)
    (hinj : ∀ v, ⟪v,e⟫ = 0 → ⟪x,v⟫ = 0 → A v = 0 → v = 0)
    (U : Submodule ℝ E) (hU : ∀ v ∈ U, ⟪v,e⟫ = 0 ∧ ⟪x,v⟫ = 0) :
    Module.finrank ℝ (U.map A) = Module.finrank ℝ U := by
  have hi : Function.Injective (A.domRestrict U) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    obtain ⟨he,hx⟩ := hU _ v.property
    exact Subtype.ext (hinj _ he hx hv)
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm

/-- An injective differential between tangent spaces of the same dimension
is surjective. Both tangent spaces have codimension two. -/
theorem tangent_surjective [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E)
    (he : ‖e‖ = 1) (hx : x ∈ equator e) (hp : ‖p‖ = 1) (hm : m ∈ equator p)
    (hin : ∀ v, ⟪v,e⟫ = 0 → ⟪x,v⟫ = 0 → ⟪A v,p⟫ = 0 ∧ ⟪m,A v⟫ = 0)
    (hinj : ∀ v, ⟪v,e⟫ = 0 → ⟪x,v⟫ = 0 → A v = 0 → v = 0) :
    ∀ w, ⟪w,p⟫ = 0 → ⟪m,w⟫ = 0 → ∃ v, ⟪v,e⟫ = 0 ∧ ⟪x,v⟫ = 0 ∧ A v = w := by
  have heq : (tangentPlane e x).map A = tangentPlane p m := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,hv,rfl⟩
      obtain ⟨hv₁,hv₂⟩ := mem_tangentPlane.mp hv
      exact mem_tangentPlane.mpr (hin v hv₁ hv₂)
    · rw [finrank_tangent_image A hinj _ (fun _ hv => mem_tangentPlane.mp hv)]
      exact le_of_eq (Nat.add_left_cancel
        ((finrank_tangentPlane hp hm).trans (finrank_tangentPlane he hx).symm))
  intro w hw₁ hw₂
  have hw := mem_tangentPlane.mpr ⟨hw₁,hw₂⟩
  rw [← heq] at hw
  obtain ⟨v,hv,hvw⟩ := Submodule.mem_map.mp hw
  obtain ⟨hv₁,hv₂⟩ := mem_tangentPlane.mp hv
  exact ⟨v,hv₁,hv₂,hvw⟩

/-- Transport the variational characterization of the principal curvatures.
Only the target function needs to be invariant under positive rescaling. -/
theorem spectrum_transport {n : ℕ} {Q R : E → ℝ} {k : Fin n → ℝ}
    (A : E →ₗ[ℝ] E)
    (hin : ∀ v, ⟪v,e⟫ = 0 → ⟪x,v⟫ = 0 → ⟪A v,p⟫ = 0 ∧ ⟪m,A v⟫ = 0)
    (hinj : ∀ v, ⟪v,e⟫ = 0 → ⟪x,v⟫ = 0 → A v = 0 → v = 0)
    (hsurj : ∀ w, ⟪w,p⟫ = 0 → ⟪m,w⟫ = 0 → ∃ v, ⟪v,e⟫ = 0 ∧ ⟪x,v⟫ = 0 ∧ A v = w)
    (hQ : ∀ v, Graph.direction e x v → Q v = R (A v))
    (hR : ∀ v : E, ∀ c : ℝ, 0 < c → R (c • v) = R v)
    (hs : Graph.spectrum p m R k) : Graph.spectrum e x Q k := by
  intro i
  obtain ⟨⟨U,hU,hmax⟩,hmin⟩ := hs i
  constructor
  · let V := tangentPlane e x ⊓ U.comap A
    have hV (v : E) (hv : v ∈ V) : ⟪v,e⟫ = 0 ∧ ⟪x,v⟫ = 0 :=
      mem_tangentPlane.mp hv.1
    have heq : V.map A = U := by
      apply le_antisymm
      · rintro _ ⟨v,hv,rfl⟩
        exact hv.2
      · intro w hw
        obtain ⟨hw₁,hw₂⟩ := hU.2 _ hw
        obtain ⟨v,hv₁,hv₂,rfl⟩ := hsurj w hw₁ hw₂
        exact ⟨v,⟨mem_tangentPlane.mpr ⟨hv₁,hv₂⟩,hw⟩,rfl⟩
    refine ⟨V,⟨?_,hV⟩,?_⟩
    · rw [← finrank_tangent_image A hinj V hV, heq, hU.1]
    intro v hv hn
    obtain ⟨hv₁,hv₂⟩ := hV v hv
    have hpos : 0 < ‖A v‖ := by
      apply norm_pos_iff.mpr
      intro hz
      simp [hinj v hv₁ hv₂ hz] at hn
    have hnorm : ‖‖A v‖⁻¹ • A v‖ = 1 := by simp [norm_smul,hpos.ne']
    rw [hQ v ⟨⟨hn,hv₁⟩,hv₂⟩, ← hR (A v) _ (inv_pos.mpr hpos)]
    exact hmax _ (U.smul_mem _ (show A v ∈ U from hv.2)) hnorm
  · intro V hV
    have him : Graph.plane p m i.val (V.map A) := by
      refine ⟨(finrank_tangent_image A hinj V hV.2).trans hV.1,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      obtain ⟨hv₁,hv₂⟩ := hV.2 v hv
      exact hin v hv₁ hv₂
    obtain ⟨_,⟨v,hv,rfl⟩,hn,hk⟩ := hmin _ him
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr (by intro hz; simp [hz] at hn)
    have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := by simp [norm_smul,hpos.ne']
    have hv' := V.smul_mem ‖v‖⁻¹ hv
    obtain ⟨hv₁,hv₂⟩ := hV.2 _ hv'
    refine ⟨_,hv',hnorm,?_⟩
    rw [hQ _ ⟨⟨hnorm,hv₁⟩,hv₂⟩, map_smul, hR _ _ (inv_pos.mpr hpos)]
    exact hk

end AncientSphere
