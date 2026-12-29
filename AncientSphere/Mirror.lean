module

public import AncientSphere.Limit

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection through the great sphere perpendicular to the unit vector V. -/
def mirror (V x : E) := x - (2 * ⟪x,V⟫) • V

lemma mirror_dot (V x : E) (hv : ‖V‖ = 1) : ⟪mirror V x,V⟫ = -⟪x,V⟫ := by
  rw [mirror,inner_sub_left,real_inner_smul_left,inner_self_one hv]
  ring

lemma mirror_twice (V x : E) (hv : ‖V‖ = 1) : mirror V (mirror V x) = x := by
  rw [mirror,mirror_dot V x hv,mirror,mul_neg,neg_smul]
  abel

lemma mirror_inner (V x y : E) : ⟪mirror V x,y⟫ = ⟪x,mirror V y⟫ := by
  rw [mirror,mirror,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm V y]
  ring

lemma mirror_isometry (V x y : E) (hv : ‖V‖ = 1) :
    ⟪mirror V x,mirror V y⟫ = ⟪x,y⟫ := by
  rw [mirror_inner,mirror_twice V y hv]

lemma mirror_norm (V x : E) (hv : ‖V‖ = 1) : ‖mirror V x‖ = ‖x‖ := by
  have hh := mirror_isometry V x x hv
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

lemma mirror_add_smul (V x y : E) (a : ℝ) :
    mirror V (x+a • y) = mirror V x + a • mirror V y := by
  simp only [mirror, inner_add_left,real_inner_smul_left]
  module

lemma continuous_mirror : Continuous (fun p : E × E => mirror p.1 p.2) := by
  unfold mirror
  fun_prop

end AncientSphere

