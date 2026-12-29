module

public import AncientSphere.PrincipalSpectrum
public import AncientSphere.Transport

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph
variable {n : ℕ} [FiniteDimensional ℝ E]

/-- The trace is taken after raising an index with the metric at z. -/
def traceCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => LinearMap.trace ℝ E A.toLinearMap
    map_add' := by intros; simp
    map_smul' := by intros; simp }

theorem symmetric_trace {A : E →L[ℝ] E} (h : A.toLinearMap.IsSymmetric)
    (hd : Module.finrank ℝ E = n) (m : ℕ) :
    (∑ i : Fin n, h.eigenvalues hd i.rev ^ m) = traceCLM (A ^ m) := by
  change _ = LinearMap.trace ℝ E (A ^ m).toLinearMap
  rw [ContinuousLinearMap.toLinearMap_pow,
    LinearMap.trace_eq_matrix_trace ℝ (h.eigenvectorBasis hd).toBasis,
    ← LinearMap.toMatrix_pow,h.toMatrix_eigenvectorBasis,Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  exact Equiv.sum_comp Fin.revPerm (fun i => (h.eigenvalues hd i)^m)

theorem diagonal_inner {A : E →L[ℝ] E} (h : A.toLinearMap.IsSymmetric)
    (hd : Module.finrank ℝ E = n) (w : E) :
    ⟪A w,w⟫ = ∑ i : Fin n, h.eigenvalues hd i.rev *
      ⟪w,h.eigenvectorBasis hd i.rev⟫ ^ 2 := by
  let U := h.eigenvectorBasis hd
  refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm
    (fun i => h.eigenvalues hd i * ⟪w,U i⟫^2)).symm
  have he := congrArg (fun y => ⟪A y,w⟫) (U.sum_repr w).symm
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,OrthonormalBasis.repr_apply_apply] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro i _
  have hi : A (U i) = h.eigenvalues hd i • U i := h.apply_eigenvectorBasis hd i
  rw [hi,real_inner_smul_left,real_inner_comm w (U i)]
  ring

omit [FiniteDimensional ℝ E] in
theorem frame_of_basis {e x : E} (B : OrthonormalBasis (Fin n) ℝ (tangentPlane e x)) :
    TangentFrame e x (fun i => (B i : E)) := by
  refine ⟨B.orthonormal.comp_linearIsometry (tangentPlane e x).subtypeₗᵢ,
    fun i => (real_inner_comm _ _).trans (mem_tangentPlane.mp (B i).property).1,
    fun i => (mem_tangentPlane.mp (B i).property).2,?_⟩
  intro v hv hw
  have hv₀ : v ∈ tangentPlane e x := mem_tangentPlane.mpr ⟨(real_inner_comm _ _).trans hv,hw⟩
  have heq := congrArg (fun z : tangentPlane e x => (z : E)) (B.sum_repr ⟨v,hv₀⟩).symm
  simp only [Submodule.coe_sum,Submodule.coe_smul,OrthonormalBasis.repr_apply_apply] at heq
  exact heq.trans (Finset.sum_congr rfl fun i _ =>
    congrArg (· • (B i : E)) (real_inner_comm v (B i : E)))

end Graph
end AncientSphere
