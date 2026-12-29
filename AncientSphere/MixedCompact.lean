module

public import AncientSphere.MixedForm

/-!
# Uniform estimates for the mixed forms in (6.3)

On the compact interval of heights we use the normal curvature of the
original graph as a coordinate in place of its second derivative.
Equation (6.2) then compares the two numerators on the full interval.
-/

@[expose] public section

noncomputable section

open Set Real

namespace AncientSphere.Graph

namespace CompactEstimate

private abbrev T := ℝ × ℝ × ℝ × ℝ × ℝ

private def box (a b M : ℝ) : Set T :=
  Icc a b ×ˢ Icc a b ×ˢ Icc 0 M ×ˢ Icc (-(M+1)) (M+1) ×ˢ Icc 0 M

private def second (u g p q : ℝ) :=
  cot u * (sin u ^ 2 + 2*p^2) - q * denom u g p

private def height (x : T) := mixedH x.1 x.2.1 x.2.2.1 x.2.2.2.1
  (second x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)

private def ratio (x : T) := denom x.1 x.2.2.1 x.2.2.2.1 /
  denom x.2.1 x.2.2.1 x.2.2.2.1

private def slope (x : T) := slopeFactor x.1 x.2.2.1

private theorem factor {r g : T → ℝ} {x : T}
    (hr : ContDiffAt ℝ 1 r x) (hg : ContDiffAt ℝ 1 g x)
    (hs : 0 < sin (r x)) (h : 0 ≤ g x) :
    ContDiffAt ℝ 1 (fun t => slopeFactor (r t) (g t)) x := by
  have hp : 0 < sin (r x) ^ 2 + g x := by positivity
  exact (((hr.sin.pow 2).add hg).sqrt hp.ne').div hr.sin hs.ne'

private theorem regular {x : T} (hy : 0 < sin x.1) (hu : 0 < sin x.2.1)
    (hg : 0 ≤ x.2.2.1) :
    ContDiffAt ℝ 1 height x ∧ ContDiffAt ℝ 1 ratio x ∧ ContDiffAt ℝ 1 slope x := by
  let y (t : T) := t.1
  let u (t : T) := t.2.1
  let g (t : T) := t.2.2.1
  let p (t : T) := t.2.2.2.1
  let q (t : T) := t.2.2.2.2
  have dy : ContDiffAt ℝ 1 y x := by unfold y; fun_prop
  have du : ContDiffAt ℝ 1 u x := by unfold u; fun_prop
  have dg : ContDiffAt ℝ 1 g x := by unfold g; fun_prop
  have dp : ContDiffAt ℝ 1 p x := by unfold p; fun_prop
  have dq : ContDiffAt ℝ 1 q x := by unfold q; fun_prop
  have fy := factor dy dg hy hg
  have fu := factor du dg hu hg
  have my := fy.mul ((dy.sin.pow 2).add (dp.pow 2))
  have mu := fu.mul ((du.sin.pow 2).add (dp.pow 2))
  have cy : ContDiffAt ℝ 1 (fun t => cot (y t)) x := by
    simp only [cot_eq_cos_div_sin]
    exact dy.cos.div dy.sin hy.ne'
  have cu : ContDiffAt ℝ 1 (fun t => cot (u t)) x := by
    simp only [cot_eq_cos_div_sin]
    exact du.cos.div du.sin hu.ne'
  have d2 : ContDiffAt ℝ 1 (fun t => second (u t) (g t) (p t) (q t)) x :=
    (cu.mul ((du.sin.pow 2).add (contDiffAt_const.mul (dp.pow 2)))).sub (dq.mul mu)
  have hpos : 0 < sin x.1 ^ 2 + x.2.2.1 := by positivity
  have dr := ((du.sin.pow 2).add dg).div ((dy.sin.pow 2).add dg) hpos.ne'
  have da := (cy.mul (((du.sin.pow 2).add (dp.pow 2)).add (dr.mul (dp.pow 2)))).sub d2
  exact ⟨da.div my (denom_pos (p x) hy hg).ne',my.div mu (denom_pos (p x) hu hg).ne',fy⟩

private theorem bound {a b M : ℝ} {f : T → ℝ}
    (hf : ∀ x ∈ box a b M, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ box a b M, f x ≤ C ∧
      ∀ y ∈ box a b M, |f x - f y| ≤ C * dist x y := by
  have hc : IsCompact (box a b M) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hv : Convex ℝ (box a b M) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
      ((convex_Icc _ _).prod (convex_Icc _ _))))
  have hd : ContDiffOn ℝ 1 f (box a b M) := fun x hx => (hf x hx).contDiffWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨L,hL⟩ := hd.exists_lipschitzOnWith one_ne_zero hv hc
  refine ⟨max 1 (max B L),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hb : f x ≤ B := (le_abs_self _).trans (by simpa using hB x hx)
  refine ⟨hb.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro y hy
  rw [← Real.dist_eq]
  exact (hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

end CompactEstimate

open CompactEstimate

private theorem mixed_ratio_bound {u y g p r C : ℝ} (hy : 0 < y)
    (hyu : y ≤ u) (hu : u < π) (hg : 0 ≤ g) (hq : 0 ≤ quotient u g p r)
    (hc : denom y g p / denom u g p ≤ C) :
    quotient u g p r ≤ C * mixedH y u g p r := by
  have su := sin_pos_of_pos_of_lt_pi (hy.trans_le hyu) hu
  have sy := sin_pos_of_pos_of_lt_pi hy (hyu.trans_lt hu)
  have du := denom_pos p su hg
  have dy := denom_pos p sy hg
  have hm : mixedA u u g p r ≤ mixedA y u g p r :=
    (eq_6_2_full hu hg).antitoneOn ⟨hy,hyu⟩ ⟨hy.trans_le hyu,le_rfl⟩ hyu
  rw [← mixedH_diag su hg,mixedH] at hq ⊢
  have hp := (le_div_iff₀ du).mp hq
  rw [zero_mul] at hp
  rw [mixedH]
  refine (div_le_div_of_nonneg_right hm du.le).trans ?_
  calc
    _ = denom y g p / denom u g p * (mixedA y u g p r / denom y g p) := by
      rw [div_mul_div_comm,mul_comm (denom y g p),mul_div_mul_right _ _ dy.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (div_nonneg (hp.trans hm) dy.le)

/-- The bounds in (6.3) hold throughout every closed height interval in
(0,π). The original Rayleigh quotient may vanish. -/
theorem mixed_compact {a b M : ℝ} (ha : 0 < a) (hb : b < Real.pi) (hab : a ≤ b) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc a b, ∀ g ∈ Icc 0 M, ∀ p : ℝ, p^2 ≤ g →
      ∀ r : ℝ, quotient u g p r ∈ Icc 0 M →
      ∀ y ∈ Icc a u, ∀ z ∈ Icc a u,
        mixedH y u g p r ≤ C ∧ quotient u g p r ≤ C * mixedH y u g p r ∧
        |mixedH y u g p r - mixedH z u g p r| ≤ C * |y-z| ∧ slopeFactor y g ≤ C ∧
        |slopeFactor y g - slopeFactor z g| ≤ C * |y-z| := by
  have hs {u} (hu : u ∈ Icc a b) := sin_pos_of_pos_of_lt_pi (ha.trans_le hu.1) (hu.2.trans_lt hb)
  have hr (x : T) (hx : x ∈ box a b M) :=
    regular (x := x) (hs hx.1) (hs hx.2.1) hx.2.2.1.1
  obtain ⟨D,hD,h⟩ := bound (f := height) fun x hx => (hr x hx).1
  obtain ⟨R,hR,h'⟩ := bound (f := ratio) fun x hx => (hr x hx).2.1
  obtain ⟨S,hS,h''⟩ := bound (f := slope) fun x hx => (hr x hx).2.2
  let C := D + R + S + (b-a) + M
  have d : D ≤ C := by unfold C; linarith
  have e : R ≤ C := by unfold C; linarith
  have s : S ≤ C := by unfold C; linarith
  refine ⟨C,hD.trans_le d,?_⟩
  intro u hu g hg p hp r hq y hy z hz
  have hp' : p ∈ Icc (-(M+1)) (M+1) := by
    constructor <;> nlinarith [hg.2,sq_nonneg (p-1/2),sq_nonneg (p+1/2)]
  let q := quotient u g p r
  let X : ℝ → T := fun w => (w,u,g,p,q)
  have hx (w) (hw : w ∈ Icc a u) : X w ∈ box a b M :=
    ⟨⟨hw.1,hw.2.trans hu.2⟩,hu,hg,hp',hq⟩
  have he : second u g p q = r := by
    rw [second,show q = quotient u g p r from rfl,quotient,div_mul_cancel₀ _ (denom_pos _ (hs hu) hg.1).ne']
    ring
  have he' (w) : height (X w) = mixedH w u g p r := by
    simp only [height,X,he]
  have hd : dist (X y) (X z) = |y-z| := by
    rw [Prod.dist_eq]
    change max (dist y z) (dist (u,g,p,q) (u,g,p,q)) = _
    rw [dist_self,max_eq_left dist_nonneg,Real.dist_eq]
  have hy' := hx y hy
  have hz' := hx z hz
  have H := h _ hy'
  have S' := h'' _ hy'
  refine ⟨(he' y).symm.trans_le (H.1.trans d),?_,?_,S'.1.trans s,?_⟩
  · exact mixed_ratio_bound (ha.trans_le hy.1) hy.2 (hu.2.trans_lt hb) hg.1 hq.1
      ((h' _ hy').1.trans e)
  · rw [← he' y,← he' z,← hd]
    exact (H.2 _ hz').trans (mul_le_mul_of_nonneg_right d dist_nonneg)
  · rw [← hd]
    exact (S'.2 _ hz').trans (mul_le_mul_of_nonneg_right s dist_nonneg)

end AncientSphere.Graph
