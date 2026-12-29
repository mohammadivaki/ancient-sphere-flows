module

public import AncientSphere.Graph

/-!
# Round tangent directions

For a hypersurface of dimension at least one, a unit vector orthogonal to
both the pole and the polar direction exists at every point of the equator.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_direction (hd : 3 ≤ Module.finrank ℝ E) (e x : E) :
    ∃ v, Graph.direction e x v := by
  let S := Submodule.span ℝ ({e,x} : Set E)
  have hs : Module.finrank ℝ S ≤ 2 := by
    refine (finrank_span_le_ncard _ (Set.finite_singleton x |>.insert e)).trans ?_
    by_cases h : e = x
    · simp [h]
    · exact (Set.ncard_pair h).le
  have hp : 0 < Module.finrank ℝ Sᗮ := by
    have := S.finrank_add_finrank_orthogonal
    omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have hn : 0 < ‖(v:E)‖ := norm_pos_iff.mpr (fun h => hv (Subtype.ext h))
  have he : e ∈ S := Submodule.subset_span (by simp)
  have hx : x ∈ S := Submodule.subset_span (by simp)
  refine ⟨‖(v:E)‖⁻¹ • (v:E),⟨⟨?_,?_⟩,?_⟩⟩
  · simp [norm_smul,inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_left,Submodule.inner_left_of_mem_orthogonal he v.property,mul_zero]
  · rw [real_inner_smul_right,Submodule.inner_right_of_mem_orthogonal hx v.property,mul_zero]

lemma exists_equator (hd : 3 ≤ Module.finrank ℝ E) (e : E) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪v,e⟫ = 0 := by
  obtain ⟨v,hv⟩ := exists_direction hd e e
  exact ⟨v,hv.1⟩

end AncientSphere

