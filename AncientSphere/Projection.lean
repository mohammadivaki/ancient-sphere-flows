module

public import AncientSphere.Limit

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Stereo

/-- Stereographic projection from -y onto the hyperplane perpendicular to y. -/
def d (y x : E) := 1 + ⟪x,y⟫
def proj (y x : E) := (d y x)⁻¹ • (x+y) - y
def normal (y x n : E) := n - ⟪n,y⟫ • (proj y x + y)
def lift (y : E) (p : E × E) := (proj y p.1, normal y p.1 p.2)

variable {x y z n : E}

lemma proj_add (y x : E) : proj y x + y = (d y x)⁻¹ • (x+y) := sub_add_cancel _ _

lemma lower (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖n‖ = 1)
    (hxn : 0 ≤ ⟪x,n⟫) {ε : ℝ} (he : 0 < ε) (hyn : ε ≤ ⟪y,n⟫) :
    ε^2 / 2 ≤ d y x := by
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (x+y) n)
  rw [inner_add_left,hn,mul_one] at hh
  have hj : ε ≤ ‖x+y‖ := by linarith
  have hk := pow_le_pow_left₀ he.le hj 2
  rw [norm_add_sq_real,hx,hy] at hk
  unfold d
  linarith

lemma orth (hy : ‖y‖ = 1) (hd : 0 < d y x) : ⟪proj y x,y⟫ = 0 := by
  rw [proj,inner_sub_left,real_inner_smul_left,inner_add_left,inner_self_one hy,add_comm ⟪x,y⟫]
  exact sub_eq_zero.mpr (inv_mul_cancel₀ hd.ne')

lemma plane (hy : ‖y‖ = 1) (hd : 0 < d y x) : ⟪normal y x n,y⟫ = 0 := by
  rw [normal,inner_sub_left,real_inner_smul_left,inner_add_left,orth hy hd,inner_self_one hy]
  ring

lemma norm_aux (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : 0 < d y x) :
    ‖proj y x + y‖^2 = 2 / d y x := by
  rw [proj_add,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,hx,hy,
    show (1:ℝ)^2 + 2 * ⟪x,y⟫ + 1^2 = 2 * d y x by unfold d; ring]
  field_simp

lemma norm_proj (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : 0 < d y x) :
    ‖proj y x‖^2 = 2 / d y x - 1 := by
  have h := norm_aux hx hy hd
  rw [norm_add_sq_real,orth hy hd,hy] at h
  linarith

lemma norm_normal (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖n‖ = 1)
    (hxn : ⟪x,n⟫ = 0) (hd : 0 < d y x) : ‖normal y x n‖ = 1 := by
  have he : ⟪n,proj y x + y⟫ = (d y x)⁻¹ * ⟪n,y⟫ := by
    rw [proj_add,real_inner_smul_right,inner_add_right,real_inner_comm x n,hxn,zero_add]
  have hs : ‖normal y x n‖^2 = 1 := by
    rw [normal,norm_sub_sq_real,real_inner_smul_right,he,hn,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,norm_aux hx hy hd]
    ring
  nlinarith [norm_nonneg (normal y x n)]

lemma score (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : 0 < d y x) (m : E) :
    ⟪proj y x,m⟫ + (1 - ‖proj y x‖^2) * ⟪y,m⟫ / 2 = ⟪x,m⟫ / d y x := by
  rw [norm_proj hx hy hd,proj,inner_sub_left,real_inner_smul_left,inner_add_left]
  ring

lemma inradius (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxn : ⟪x,n⟫ = 0)
    (hd : 0 < d y x) : -⟪proj y x,normal y x n⟫ = ⟪y,n⟫ / d y x := by
  have hs := score hx hy hd n
  rw [hxn,zero_div,norm_proj hx hy hd] at hs
  rw [normal,inner_sub_right,real_inner_smul_right,inner_add_right,orth hy hd,
    real_inner_self_eq_norm_sq,norm_proj hx hy hd,real_inner_comm y n]
  simp only [div_eq_mul_inv] at hs ⊢
  linarith

lemma gap_sq (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1)
    (hd : 0 < d y x) (hz' : 0 < d y z) :
    ‖proj y z - proj y x‖^2 = 2 * (1-⟪z,x⟫) / (d y z * d y x) := by
  rw [← add_sub_add_right_eq_sub (proj y z) (proj y x) y,norm_sub_sq_real,
    norm_aux hz hy hz', norm_aux hx hy hd,proj_add,proj_add,real_inner_smul_left,
    real_inner_smul_right,inner_add_left,inner_add_right,inner_add_right,
    inner_self_one hy,real_inner_comm x y]
  field_simp
  unfold d
  ring

/-- In the image, the supporting plane separates every other boundary point
strictly. The quadratic term comes from the fixed ball about y. -/
theorem distance_plane (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1)
    (hxn : ⟪x,n⟫ = 0) (hd : 0 < d y x) (hz' : 0 < d y z) :
    ⟪proj y z - proj y x,normal y x n⟫ =
    ⟪z,n⟫ / d y z + ⟪y,n⟫ * ‖proj y z - proj y x‖^2 / 2 := by
  have hs := score hx hy hd n
  have hu := score hz hy hz' n
  rw [hxn,zero_div] at hs
  rw [normal,inner_sub_right,real_inner_smul_right,inner_sub_left,inner_sub_left,
    inner_add_right,inner_add_right,orth hy hd,orth hy hz',real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_comm y n]
  linarith

end Stereo
end AncientSphere

