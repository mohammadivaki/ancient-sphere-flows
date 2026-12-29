module

public import AncientSphere.SpatialJet

/-!
# Uniform bounds on the compact comparison cylinder

In an arbitrary meridian chart the radius stays away from both poles.
The first and last principal curvatures bound every normal curvature.
The estimates apply on both sides of the equator.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace AncientSphere.Graph.Solution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a b t : ℝ} {e x v : E}

/-- The line spanned by a unit tangent direction is a competitor for the
first eigenvalue. Its two unit vectors have the same normal curvature. -/
theorem first_le_normal [NeZero n] (u : Solution F e a b)
    (ht : t ∈ Icc a b) (hx : x ∈ equator e) (hv : direction e x v) :
    u.k t x 0 ≤ normalCurvature (u.r t) x (u.g t x) v := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv.1.1]; norm_num)
  let U := Submodule.span ℝ ({v} : Set E)
  have hu : plane e x 0 U := by
    refine ⟨finrank_span_singleton hv0,?_⟩
    intro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [real_inner_smul_left,real_inner_smul_right,hv.1.2,hv.2]
  obtain ⟨w,hw,hn,hh⟩ := (u.curv t ht x hx 0).2 U hu
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [norm_smul,hv.1.1,mul_one,Real.norm_eq_abs] at hn
  have hc : c = 1 ∨ c = -1 := (sq_eq_sq_iff_eq_or_eq_neg).mp (by rw [← sq_abs,hn])
  rcases hc with rfl|rfl
  · rwa [one_smul] at hh
  · rwa [neg_one_smul,normalCurvature_neg] at hh

variable [FiniteDimensional ℝ E]

/-- Every competing plane for the last eigenvalue is the entire tangent plane. -/
theorem normal_le_last (u : Solution F e a b) (ht : t ∈ Icc a b)
    (hx : x ∈ equator e) (hv : direction e x v) (i : Fin n) (hi : i.val + 1 = n) :
    normalCurvature (u.r t) x (u.g t x) v ≤ u.k t x i := by
  obtain ⟨U,hU,hk⟩ := (u.curv _ ht _ hx i).1
  have he : U = tangentPlane e x := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact fun w hw => mem_tangentPlane.mpr (hU.2 w hw)
    · rw [hU.1,hi]
      have h := finrank_tangentPlane u.pole hx
      rw [u.dimension] at h
      omega
  apply hk v _ hv.1.1
  rw [he]
  exact mem_tangentPlane.mpr ⟨hv.1.2,hv.2⟩

theorem grad_sq_le (u : Solution F e a b)
    (ht : t ∈ Icc a b) (hx : x ∈ equator e) (hv : direction e x v) :
    (grad (u.r t) x v)^2 ≤ u.g t x := by
  obtain ⟨G,_,hG⟩ := u.spatial_jet ht hx
  have hb : BddAbove (range fun w : {w // direction e x w} => (grad (u.r t) x w.val)^2) := by
    refine ⟨‖G‖^2,?_⟩
    rintro _ ⟨w,rfl⟩
    let W : tangentPlane e x :=
      ⟨w.val,mem_tangentPlane.mpr ⟨w.property.1.2,w.property.2⟩⟩
    have hw : ‖W‖ = 1 := w.property.1.1
    change grad (u.r t) x W.val ^ 2 ≤ ‖G‖ ^ 2
    rw [(hG W hw).1,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm G W).trans
      (by rw [hw,mul_one])) 2
  rw [u.grad_sq _ ht _ hx]
  exact le_ciSup hb ⟨v,hv⟩

variable [NeZero n]

theorem cylinder_bounds (u : Solution F e a b)
    (hne : (Icc a b ×ˢ equator e).Nonempty) {d : ℝ} (hd : 0 < d) (hd' : d ≤ π/4) :
    ∃ l r M : ℝ, 0 < l ∧ l ≤ d ∧ d ≤ r ∧ r < π ∧ 0 < M ∧
      ∀ t ∈ Icc a b, ∀ x ∈ equator e, u.r t x ∈ Icc l r ∧ u.g t x ∈ Icc 0 M ∧
        ∀ v, direction e x v → (grad (u.r t) x v)^2 ≤ u.g t x ∧
          normalCurvature (u.r t) x (u.g t x) v ∈ Icc 0 M := by
  let i : Fin n := ⟨n-1,Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hi : i.val + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
  have hc : IsCompact (Icc a b ×ˢ equator e) := isCompact_Icc.prod (compact_equator e)
  obtain ⟨⟨t₁,x₁⟩,h₁,hmin⟩ := hc.exists_isMinOn hne u.rc
  obtain ⟨⟨t₂,x₂⟩,h₂,hmax⟩ := hc.exists_isMaxOn hne u.rc
  obtain ⟨⟨t₃,x₃⟩,_,hg⟩ := hc.exists_isMaxOn hne u.gc
  obtain ⟨⟨t₄,x₄⟩,_,hk⟩ := hc.exists_isMaxOn hne ((continuous_apply i).comp_continuousOn u.kc)
  refine ⟨min d (u.r t₁ x₁),max d (u.r t₂ x₂),max 1 (max (u.g t₃ x₃) (u.k t₄ x₄ i)),
    lt_min hd (u.radius _ h₁.1 _ h₁.2).1,min_le_left _ _,le_max_left _ _,
    max_lt (by linarith [pi_pos]) (u.radius _ h₂.1 _ h₂.2).2,
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t ht x hx
  have h : (t,x) ∈ Icc a b ×ˢ equator e := ⟨ht,hx⟩
  refine ⟨⟨(min_le_right _ _).trans (hmin h),(hmax h).trans (le_max_right _ _)⟩,
    ⟨u.g_nonneg _ ht _ hx,(hg h).trans ((le_max_left _ _).trans (le_max_right _ _))⟩,?_⟩
  intro v hv
  exact ⟨u.grad_sq_le ht hx hv,u.normal_nonneg ht hx hv,
    (u.normal_le_last ht hx hv i hi).trans ((hk h).trans
      ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem cylinder_strict (u : Solution F e a b)
    (hne : (Icc a b ×ˢ equator e).Nonempty)
    (hp : ∀ t ∈ Icc a b, ∀ x ∈ equator e, ∀ i, 0 < u.k t x i) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, ∀ x ∈ equator e, ∀ v, direction e x v →
      c ≤ normalCurvature (u.r t) x (u.g t x) v := by
  obtain ⟨⟨s,y⟩,hy,hmin⟩ := (isCompact_Icc.prod (compact_equator e)).exists_isMinOn hne
    ((continuous_apply (0 : Fin n)).comp_continuousOn u.kc)
  exact ⟨u.k s y 0,hp _ hy.1 _ hy.2 0,fun t ht x hx v hv =>
    (hmin (a := (t,x)) ⟨ht,hx⟩).trans (u.first_le_normal ht hx hv)⟩

end AncientSphere.Graph.Solution
