module

public import AncientSphere.ReflectionC1
public import AncientSphere.Symmetry

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open AncientSphere.Graph Real

/-- Definition 6.2(1). Heights are π/2 minus the polar radii.
The two points must have the same equatorial projection. -/
def Above (S T : Set E) (e : E) :=
  ∀ x ∈ equator e, ∀ r ∈ Ioo (0:ℝ) π, ∀ s ∈ Ioo (0:ℝ) π,
    arc e x r ∈ S → arc e x s ∈ T → π/2 - s ≤ π/2 - r

/-- Definition 6.2(2). -/
def OneSided (S T : Set E) (e V : E) :=
  Above (mirror V '' plusSide S V) (minusSide T V) e

variable {C : Set E} {B : Set (E × E)} {e V x : E} {r s : ℝ}

/-- The supporting plane at the point of radius s bounds all radii
on the same meridian. -/
theorem meridian_order (bd : Body C B) (hi : HasPole B e)
    (ho : ∀ p ∈ B, ⟪p.1,p.2⟫ = 0)
    (hr : r ∈ Ioo (0:ℝ) π) (hs : s ∈ Ioo (0:ℝ) π)
    (h : arc e x r ∈ C) (h' : arc e x s ∈ Prod.fst '' B) : r ≤ s := by
  obtain ⟨p,hp,heq⟩ := h'
  have hu := (bd.supports p hp).2 _ h
  have hv := ho p hp
  rw [heq,StarAbout.cotangent hs,real_inner_smul_left] at hv
  have hz := (mul_eq_zero.mp hv).resolve_left (sin_pos_of_mem_Ioo hs).ne'
  rw [StarAbout.cotangent hr,real_inner_smul_left] at hu
  have hw := nonneg_of_mul_nonneg_right hu (sin_pos_of_mem_Ioo hr)
  rw [inner_add_left,real_inner_smul_left] at hz hw
  apply (cot_order hs hr).mp
  apply le_of_mul_le_mul_right _ (hi p hp)
  linarith

theorem Reflects.one_sided (h : Reflects C V) (bd : Body C B) (hi : HasPole B e)
    (ho : ∀ p ∈ B, ⟪p.1,p.2⟫ = 0) : OneSided (Prod.fst '' B) (Prod.fst '' B) e V := by
  rintro x _ r hr s hs ⟨y,⟨⟨p,hp,hp'⟩,hy⟩,he⟩ hneg
  apply sub_le_sub_left
  apply meridian_order bd hi ho hr hs _ hneg.1
  rw [← he]
  exact h y (hp' ▸ bd.boundary p hp) hy

/-- Proposition 6.4 for an interval of inclinations. The same positive
constant controls the height and all its directional derivatives. -/
theorem proposition_6_4_uniform [FiniteDimensional ℝ E] (hd : 3 ≤ Module.finrank ℝ E)
    {δ₁ δ₀ : ℝ} (h₁ : 0 < δ₁) (h₀ : δ₁ ≤ δ₀) (hδ : δ₀ < π/4) :
    ∃ α : ℝ, 0 < α ∧ ∀ (e V : E) (δ : ℝ), ‖e‖ = 1 → ‖V‖ = 1 →
      δ ∈ Icc δ₁ δ₀ → ⟪e,V⟫ = -sin δ →
      ∀ (C : Set E) (B : Set (E × E)) (f : E → ℝ),
      Body C B → IsCompact B → Covers C B → (∀ p ∈ B, ‖p.1‖ = 1) →
      (∀ p ∈ B, ⟪p.1,p.2⟫ = 0) → HasPole B e → HeightGraph C e f →
      (∀ x ∈ equator e, f x ∈ Icc 0 α ∧ ∀ v, direction e x v →
        DifferentiableAt ℝ (along f x v) 0 ∧ |grad f x v| ≤ α) →
      StarAbout (mirror V '' (Prod.fst '' B)) e ∧
        OneSided (Prod.fst '' B) (Prod.fst '' B) e V := by
  obtain ⟨c,hc,hbar⟩ := lemma_6_3_ii (E := E) (h₁.le.trans h₀) hδ
  let d := sin δ₁
  have hp : 0 < d := sin_pos_of_pos_of_lt_pi h₁ (by linarith [pi_pos])
  let a := d/(2*π)
  have ha : 0 < a := by unfold a; positivity
  let α := min c (min (π/4) (a/2))
  refine ⟨α,by unfold α; positivity,?_⟩
  intro e V δ he hv ht hV C B f bd hc' cov hn ho hi hg hsmall
  have hb (x : E) (hx : x ∈ equator e) : f x ∈ Icc (0:ℝ) (π/4) :=
    ⟨(hsmall x hx).1.1,(hsmall x hx).1.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hlip := arc_lipschitz hd (u := f) (e := e) ha.le
    (fun x hx v h => ((hsmall x hx).2 v h).1)
    (fun x hx v h => ((hsmall x hx).2 v h).2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨(hbar e V δ he hv ⟨h₁.le.trans ht.1,ht.2⟩ hV C B f bd hc' cov ho hi hg ?_).2.2,?_⟩
  · intro x hx
    rw [abs_of_nonneg (hb x hx).1]
    exact (hsmall x hx).1.2.trans (min_le_left _ _)
  rintro x hx r hr s hs ⟨y,⟨hy,hpos⟩,heq⟩ hy'
  obtain ⟨p,hp',hp''⟩ := hy
  have hz : ⟪y,p.2⟫ = 0 := hp'' ▸ ho _ hp'
  have hy₀ : y ≠ e := by intro h; rw [h] at hz; exact (hi _ hp').ne' hz
  have hy₁ : y ≠ -e := by
    intro h
    rw [h,inner_neg_left,neg_eq_zero] at hz
    exact (hi _ hp').ne' hz
  obtain ⟨z,hz',b,hb',_,hyb⟩ := HeightGraph.to_arc he (hp'' ▸ hn _ hp') hy₀ hy₁
  have hr' (w : E) (hw : w ∈ equator e) : π/2-f w ∈ Ioo (0:ℝ) π :=
    ⟨by linarith [(hb w hw).2,pi_pos],by linarith [(hb w hw).1,pi_pos]⟩
  have hby : b = π/2 - f z := by
    refine le_antisymm ((hg z hz' b hb').mp ?_)
      (meridian_order bd hi ho (hr' z hz') hb' ((hg z hz' _ (hr' z hz')).mpr le_rfl) ?_)
    · rw [hyb,← hp'']
      exact bd.boundary _ hp'
    · exact ⟨p,hp',hp''.trans hyb.symm⟩
  rw [hby] at hyb
  have htilt : d ≤ -⟪e,V⟫ := by
    rw [hV,neg_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [ht.2,pi_pos]) ht.1
  have hR := proposition_6_4 he hv hp htilt ha.le le_rfl hb hlip hz' hx hr
    (by rwa [hyb]) (by rwa [hyb])
  exact sub_le_sub_left (meridian_order bd hi ho hr hs ((hg x hx r hr).mpr hR) hy'.1) _

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}


/-- Lemma 6.5 with the ordering of Definition 6.2 between the actual
positive and negative parts of the hypersurface. -/
theorem Flow.lemma_6_5_above [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X]
    (f : Flow F K M P N k) (hF : Speed F) (dim : Module.finrank ℝ E = n+2)
    (reg : Regular F k) (he : ‖e‖ = 1) {u : ℝ → E → ℝ}
    (hC : BackwardC1 (Round.times (diag F)) K e u) :
    ∃ T ∈ Round.times (diag F), ∀ b ∈ Round.times (diag F), b ≤ T →
      ∀ V : E, ‖V‖ = 1 → ⟪e,V⟫ < 0 → -⟪e,V⟫ ≤ sin (π/8) →
        StarAbout (mirror V '' (range (P b))) e ∧ OneSided (range (P b)) (range (P b)) e V := by
  obtain ⟨T,hT,h⟩ := f.lemma_6_5 hF dim reg he hC
  obtain ⟨s,hs,hsmall⟩ := hC (π/16) (by positivity)
  refine ⟨min T s,min_rec (fun _ => hT) (fun _ => hs),?_⟩
  intro b hb hle V hv ht hangle
  obtain ⟨hi,hg,hs'⟩ := hsmall b hb (hle.trans (min_le_right _ _))
  have bd := f.body b hb
  have hp := (hg.hemisphere bd he hi (fun x hx =>
    ⟨(hs' x hx).1.1,(hs' x hx).1.2.trans (by linarith [pi_pos])⟩)).2
  have hpol : HasPole (M b) e := fun _ hq => hp _ (bd.supports _ hq)
  have ho : ∀ p ∈ M b, ⟪p.1,p.2⟫ = 0 := by
    rw [f.boundary b hb]
    rintro _ ⟨y,rfl⟩
    exact f.tangent _ hb y
  have heq : Prod.fst '' M b = range (P b) := by
    rw [f.boundary _ hb]
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩
  rw [← heq]
  refine ⟨?_,(h b hb (hle.trans (min_le_left _ _)) V hv ht hangle).one_sided bd hpol ho⟩
  have hV := lemma_6_3_small bd he hpol hv ht.le hangle hg (fun x hx => by
    rw [abs_of_nonneg (hs' x hx).1.1]
    exact (hs' x hx).1.2)
  exact StarAbout.reflected_of_pole bd (f.compact hb) (f.covers b hb) ho he hv
    (fun p hq => hV _ (bd.supports p hq))

end AncientSphere

