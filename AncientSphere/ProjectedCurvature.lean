module

public import AncientSphere.Projection
public import AncientSphere.Blaschke

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Stereo

variable {x n y v : E} {H ε : ℝ} {M : Set (E × E)} {K : Set E}

def pull (y x v : E) := d y x • v - ⟪x,v⟫ • (x+y)

lemma pull_tangent (hx : ‖x‖ = 1) : ⟪x,pull y x v⟫ = 0 := by
  rw [pull,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    inner_add_right,inner_self_one hx,d]
  ring

lemma pull_inner (hyv : ⟪y,v⟫ = 0) (hd : 0 < d y x) (n : E) :
    ⟪n,pull y x v⟫ = d y x * ⟪normal y x n,v⟫ - ⟪x,v⟫ * ⟪n,x⟫ := by
  rw [pull,normal,proj_add,inner_sub_right,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,inner_add_right,
    inner_add_left,hyv]
  field_simp
  ring

lemma pull_norm (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hyv : ⟪y,v⟫ = 0) :
    ‖pull y x v‖^2 = (d y x)^2 * ‖v‖^2 := by
  rw [pull,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    inner_add_right,real_inner_comm x v,real_inner_comm y v,hyv,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs, Real.norm_eq_abs,sq_abs,sq_abs,
    norm_add_sq_real,hx,hy,d]
  ring

lemma proj_deriv {X : ℝ → E} (hX : X 0 = x) (hd : 0 < d y x)
    (hy : ‖y‖ = 1) (hyv : ⟪y,v⟫ = 0) (dX : HasDerivAt X (pull y x v) 0) :
    HasDerivAt (fun s => proj y (X s)) v 0 := by
  have hh : HasDerivAt (fun s => d y (X s)) (-(⟪x,v⟫ * d y x)) 0 := by
    have hh := (dX.inner ℝ (hasDerivAt_const _ y)).const_add 1
    rw [inner_zero_right,zero_add,pull,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_comm y v,hyv,inner_add_left,inner_self_one hy] at hh
    convert! hh using 1
    unfold d
    ring
  have h := (((hh.inv (by simpa [hX] using hd.ne')).smul (dX.add_const y)).sub_const y)
  convert! h using 1
  simp only [Pi.inv_apply,hX,pull,neg_neg,smul_sub,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  rw [show ⟪x,v⟫ * d y x / d y x ^ 2 = (d y x)⁻¹ * ⟪x,v⟫ by field_simp]
  abel

lemma normal_deriv {X N : ℝ → E} {w : E} (hX : X 0 = x) (hN : N 0 = n)
    (dX : HasDerivAt (fun s => proj y (X s)) v 0) (dN : HasDerivAt N w 0) :
    HasDerivAt (fun s => normal y (X s) (N s)) (normal y x w - ⟪n,y⟫ • v) 0 := by
  have hh := dN.sub ((dN.inner ℝ (hasDerivAt_const _ y)).smul (dX.add_const y))
  simp only [inner_zero_right,zero_add,hX,hN] at hh
  convert! hh using 1
  unfold normal
  abel


theorem projected_curve (h : NormalLift M H) (hy : ‖y‖ = 1)
    {p : E × E} (hp : p ∈ M) (hd : 0 < d y p.1) (hyv : ⟪y,v⟫ = 0)
    (hv : ⟪(lift y p).2,v⟫ = 0) :
    ∃ (X N : ℝ → E) (w : E), X 0 = (lift y p).1 ∧ N 0 = (lift y p).2 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), (X s,N s) ∈ lift y '' M) ∧ HasDerivAt X v 0 ∧ HasDerivAt N w 0 ∧
      -⟪w,v⟫ ≤ (2*H + 1) * ‖v‖ ^ 2 := by
  have hn : ⟪p.2,pull y p.1 v⟫ = 0 := by
    change ⟪normal y p.1 p.2,v⟫ = 0 at hv
    rw [pull_inner hyv hd,hv,real_inner_comm p.1 p.2,h.orth p hp]
    ring
  obtain ⟨X,N,w,hX,hN,hM,dX,dN,hw⟩ :=
    h.curve p hp _ (pull_tangent (h.point p hp)) hn
  have hwx : ⟪w,p.1⟫ = 0 := by
    have hh : HasDerivAt (fun s => ⟪N s,X s⟫) 0 0 :=
      (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
        (hM.mono fun s hs => (real_inner_comm _ _).trans (h.orth _ hs))
    have hj := (dN.inner ℝ dX).unique hh
    rwa [hX,hN,hn,zero_add] at hj
  have hz := proj_deriv hX hd hy hyv dX
  refine ⟨_,_,_,congrArg (proj y) hX,?_,?_,hz,normal_deriv hX hN hz dN,?_⟩
  · simp [hX,hN,lift]
  · exact hM.mono fun s hs => ⟨(X s,N s),hs,rfl⟩
  · rw [pull_inner hyv hd,hwx,pull_norm (h.point p hp) hy hyv] at hw
    have h1 : -⟪normal y p.1 w,v⟫ ≤ H * d y p.1 * ‖v‖ ^ 2 := by
      apply le_of_mul_le_mul_left _ hd
      linarith
    have h2 : d y p.1 ≤ 2 := by unfold d; linarith [le_one_inner (h.point p hp) hy]
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 h.pos) (sq_nonneg ‖v‖)
    have h4 := mul_le_mul_of_nonneg_right (le_one_inner (h.normal p hp) hy) (sq_nonneg ‖v‖)
    linarith


/-- Strict convexity of the stereographic image. Its inward supporting
plane has a quadratic separation from the other points of the image,
with the same constant for all the early time slices. -/
theorem strict_convexity (h : NormalLift M H) (bd : Body K M) (hy : ‖y‖ = 1)
    (he : 0 < ε) (hi : ∀ p ∈ M, ε ≤ ⟪y,p.2⟫)
    {p q : E × E} (hp : p ∈ M) (hq : q ∈ M) :
    ε * ‖(lift y q).1 - (lift y p).1‖^2 / 2 ≤
        ⟪(lift y q).1 - (lift y p).1,(lift y p).2⟫ ∧
      ((lift y q).1 ≠ (lift y p).1 →
        0 < ⟪(lift y q).1 - (lift y p).1,(lift y p).2⟫) := by
  have hd (w : E × E) (hw : w ∈ M) : 0 < d y w.1 :=
    lt_of_lt_of_le (by positivity) (lower (h.point w hw) hy (h.normal w hw)
      (h.orth w hw).ge he (hi w hw))
  have hl : ε * ‖(lift y q).1 - (lift y p).1‖^2 / 2 ≤
      ⟪(lift y q).1 - (lift y p).1,(lift y p).2⟫ := by
    simp only [lift,distance_plane (h.point p hp) (h.point q hq) hy (h.orth p hp)
      (hd p hp) (hd q hq)]
    refine le_add_of_nonneg_of_le
      (div_nonneg ((bd.supports p hp).2 _ (bd.boundary _ hq)) (hd q hq).le) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hi p hp) (sq_nonneg _)) (by norm_num)
  refine ⟨hl,fun hne => lt_of_lt_of_le ?_ hl⟩
  have hx := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  positivity

/-- Lemma 5.2(1). The projected hypersurfaces are strictly convex with uniformly
bounded second fundamental form. The empty cap at -y bounds the denominator. -/
theorem projection (h : NormalLift M H) (bd : Body K M) (hy : ‖y‖ = 1)
    (he : 0 < ε) (hi : ∀ p ∈ M, ε ≤ ⟪y,p.2⟫) :
    EuclideanLift (lift y '' M) y (2*H + 1) (ε/2) := by
  have hd (p : E × E) (hp : p ∈ M) : 0 < d y p.1 := by
    exact lt_of_lt_of_le (by positivity) (lower (h.point p hp) hy (h.normal p hp)
      (h.orth p hp).ge he (hi p hp))
  have hc : ContinuousOn (fun p : E × E => proj y p.1) M := by
    unfold proj
    exact ((show Continuous (fun p : E × E => d y p.1) by unfold d; fun_prop).continuousOn.inv₀
      (fun p hp => (hd p hp).ne') |>.smul (continuous_fst.add continuous_const).continuousOn).sub
      continuousOn_const
  have hl : ContinuousOn (lift y) M := hc.prodMk (continuous_snd.continuousOn.sub
    ((continuous_snd.inner continuous_const).continuousOn.smul (hc.add continuousOn_const)))
  refine ⟨h.compact.image_of_continuousOn hl,h.nonempty.image _,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact norm_normal (h.point p hp) hy (h.normal p hp) (h.orth p hp) (hd p hp)
  · rintro _ ⟨p,hp,rfl⟩
    exact plane hy (hd p hp)
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact le_trans (by positivity) (strict_convexity h bd hy he hi hp hq).1
  · rintro _ ⟨p,hp,rfl⟩
    change ε/2 ≤ -⟪proj y p.1,normal y p.1 p.2⟫
    rw [inradius (h.point p hp) hy (h.orth p hp) (hd p hp), le_div_iff₀ (hd _ hp)]
    unfold d
    nlinarith [hi p hp,le_one_inner (h.point p hp) hy]
  · rintro _ ⟨p,hp,rfl⟩ v hyv hv
    exact projected_curve h hy hp (hd _ hp) hyv hv

end Stereo
end AncientSphere

