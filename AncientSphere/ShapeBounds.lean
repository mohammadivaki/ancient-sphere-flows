module

public import AncientSphere.Curvature
public import AncientSphere.Directions

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph

variable [FiniteDimensional ℝ E] {n : ℕ} [NeZero n] {e x v : E}

/-- A comparison plane for the largest principal curvature is the full tangent plane. -/
theorem whole_plane (hd : Module.finrank ℝ E = n+2) (he : ‖e‖ = 1)
    (hx : x ∈ equator e) {U : Submodule ℝ E} (hU : plane e x (n-1) U)
    (hv : direction e x v) : v ∈ U := by
  let f : Fin 2 → E := ![e,x]
  let W := Submodule.span ℝ (range f)
  have hlin : LinearIndependent ℝ f := by
    refine linearIndependent_fin2.mpr ⟨?_,?_⟩
    · exact norm_ne_zero_iff.mp (by change ‖x‖ ≠ 0; rw [hx.1]; norm_num)
    · intro a ha
      change a • x = e at ha
      have hh := congrArg (fun z => ⟪z,e⟫) ha
      simp only [real_inner_smul_left,hx.2,inner_self_one he,mul_zero] at hh
      exact zero_ne_one hh
  have hw : Module.finrank ℝ W = 2 := by simpa [W] using finrank_span_eq_card hlin
  have hs : W ≤ Uᗮ := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    apply (Submodule.mem_orthogonal U (f i)).mpr
    intro w h
    fin_cases i
    · exact (hU.2 w h).1
    · exact (real_inner_comm _ _).trans (hU.2 w h).2
  have heq : W = Uᗮ := Submodule.eq_of_le_of_finrank_le hs (by
    have := U.finrank_add_finrank_orthogonal
    have := hU.1
    have := NeZero.pos n
    omega)
  have hs' : W ≤ (Submodule.span ℝ {v})ᗮ := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    fin_cases i
    · exact hv.1.2
    · exact (real_inner_comm _ _).trans hv.2
  rw [← Submodule.orthogonal_orthogonal U,← heq,Submodule.mem_orthogonal']
  exact fun z hz => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs' hz)

theorem spectrum.upper {Q : E → ℝ} {k : Fin n → ℝ} (h : spectrum e x Q k)
    (hd : Module.finrank ℝ E = n+2) (he : ‖e‖ = 1) (hx : x ∈ equator e)
    (hv : direction e x v) (hk : 0 ≤ k) :
    Q v ≤ ∑ i, k i := by
  let i : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩
  obtain ⟨U,hU,hk'⟩ := (h i).1
  exact (hk' v (whole_plane hd he hx hU hv) hv.1.1).trans
    (Finset.single_le_sum (f := k) (fun j _ => hk j) (Finset.mem_univ _))

end Graph
end AncientSphere

