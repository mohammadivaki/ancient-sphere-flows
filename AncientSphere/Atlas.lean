module

public import AncientSphere.ShapeBounds
public import AncientSphere.SphericalLimit
public import AncientSphere.Nesting

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open AncientSphere.Graph Real

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x : E} {L : E ≃ₗᵢ[ℝ] E} {a b t : ℝ}

def chartTimes (J : Set ℝ) (M : ℝ → Set (E × E)) (y : E) :=
  {t ∈ J | HasPole (M t) y}

/-- Normal curvature as normal acceleration divided by squared speed. -/
def normalAcceleration (e : E) (u : E → ℝ) (x m v : E) :=
  ⟪deriv (deriv (polarCurve e u x v)) 0,m⟫ / ‖deriv (polarCurve e u x v) 0‖ ^ 2

/-- Smooth polar coordinates on the portion of the cylinder where L e is interior.
The principal curvatures are defined variationally from ambient accelerations.
No scalar evolution equation is part of these coordinates. -/
structure PolarChart (J : Set ℝ) (M : ℝ → Set (E × E)) (P N : ℝ → X → E)
    (k : ℝ → X → Fin n → ℝ) (e : E) (L : E ≃ₗᵢ[ℝ] E) where
  r : ℝ → E → ℝ
  g : ℝ → E → ℝ
  label : ℝ → E → X
  rc : ContinuousOn (Function.uncurry r) (chartTimes J M (L e) ×ˢ equator e)
  gc : ContinuousOn (Function.uncurry g) (chartTimes J M (L e) ×ˢ equator e)
  kc : ContinuousOn (fun p => k p.1 (label p.1 p.2)) (chartTimes J M (L e) ×ˢ equator e)
  angle : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e, r t x ∈ Ioo (0:ℝ) π
  graph : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e, L (arc e x (r t x)) = P t (label t x)
  time : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e, DifferentiableAt ℝ (fun s => r s x) t
  extension : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e,
    ∃ R : ℝ × E → ℝ, ContDiffAt ℝ 2 R (t,x) ∧
      ∀ᶠ z in 𝓝 (t,x), z.2 ∈ equator e → r z.1 z.2 = R z
  spatial : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e, ∀ v, direction e x v →
    (∀ᶠ z in 𝓝 (0:ℝ), DifferentiableAt ℝ (along (r t) x v) z) ∧
    DifferentiableAt ℝ (deriv (along (r t) x v)) 0
  grad_sq : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e,
    g t x = ⨆ v : {v // direction e x v}, (grad (r t) x v.val)^2
  principal : ∀ t ∈ chartTimes J M (L e), ∀ x ∈ equator e,
    spectrum e x (normalAcceleration e (r t) x (L.symm (N t (label t x)))) (k t (label t x))

lemma open_chartTimes [CompactSpace X] (hJ : IsOpen J)
    (hc : ContinuousOn (Function.uncurry N) (J ×ˢ univ))
    (hm : ∀ s ∈ J, M s = Set.range (fun x => (P s x,N s x))) (y : E) :
    IsOpen (chartTimes J M y) := by
  let B : Set (J × X) := {p | ⟪y,N p.1 p.2⟫ ≤ 0}
  have hn : Continuous (fun p : J × X => N p.1 p.2) :=
    hc.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  have hb : IsClosed B := isClosed_le (continuous_const.inner hn) continuous_const
  have heq : chartTimes J M y = Subtype.val '' (Prod.fst '' B)ᶜ := by
    ext s
    by_cases hs : s ∈ J
    · simp [chartTimes,hs,HasPole,hm _ hs,B,Set.mem_image,Prod.exists]
    · simp [chartTimes,hs]
  rw [heq]
  exact hJ.isOpenMap_subtypeVal _ (isClosedMap_fst_of_compactSpace _ hb).isOpen_compl

namespace PolarChart
variable (c : PolarChart J M P N k e L)

omit [TopologicalSpace X] in
lemma grad_nonneg (ht : t ∈ chartTimes J M (L e)) (hx : x ∈ equator e) :
    0 ≤ c.g t x := by
  rw [c.grad_sq t ht x hx]
  exact Real.iSup_nonneg fun _ => sq_nonneg _

omit [TopologicalSpace X] in
lemma pair_mem (hm : ∀ s ∈ J, M s = Set.range (fun x => (P s x,N s x)))
    (ht : t ∈ chartTimes J M (L e)) (x : E) :
    (P t (c.label t x),N t (c.label t x)) ∈ M t := by
  rw [hm t ht.1]
  exact ⟨_,rfl⟩

omit [TopologicalSpace X] in
lemma mem (bd : ∀ s ∈ J, Body (K s) (M s))
    (hm : ∀ s ∈ J, M s = Set.range (fun x => (P s x,N s x)))
    (ht : t ∈ chartTimes J M (L e)) (hx : x ∈ equator e) :
    L (arc e x (c.r t x)) ∈ K t := by
  rw [c.graph _ ht _ hx]
  exact (bd _ ht.1).boundary _ (c.pair_mem hm ht _)


variable (c₀ : PolarChart (Round.times (diag F)) M P N k e L)
variable (h : OuterGeometry F M P N k)
variable (bd : ∀ s ∈ Round.times (diag F), Body (K s) (M s))

include h bd

lemma level (ht : t ∈ chartTimes (Round.times (diag F)) M (L e))
    (hx : x ∈ equator e) (z : ℝ) :
    L (x + z • e) ∈ K t ↔ cot (c₀.r t x) ≤ z := by
  let r := c₀.r t x
  have hs : 0 < sin r := sin_pos_of_mem_Ioo (c₀.angle _ ht _ hx)
  have heq : L (x + cot r • e) = (sin r)⁻¹ • P t (c₀.label t x) := by
    rw [← c₀.graph t ht x hx,← map_smul,arc,smul_add,smul_smul,smul_smul,
      inv_mul_cancel₀ hs.ne',one_smul,cot_eq_cos_div_sin,div_eq_inv_mul,add_comm]
  have hl := c₀.pair_mem h.image ht x
  have hp := ht.2 _ hl
  have hy : 0 < ⟪L e,N t (c₀.label t x)⟫ := hp
  have hj : L (x + z • e) =
      (sin r)⁻¹ • P t (c₀.label t x) + (z - cot r) • L e := by
    rw [← heq,map_add,map_add,map_smul,map_smul]
    module
  constructor
  · intro hm
    have hh := ((bd _ ht.1).supports _ hl).2 _ hm
    rw [hj,inner_add_left,real_inner_smul_left,real_inner_smul_left,h.orth _ ht.1,
      mul_zero,zero_add] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hy)
  · intro hz
    refine (bd _ ht.1).closedHull _ fun p hp' => ?_
    rw [hj,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact add_nonneg (mul_nonneg (by positivity)
      (((bd _ ht.1).supports _ hp').2 _ ((bd _ ht.1).boundary _ hl)))
      (mul_nonneg (sub_nonneg.mpr hz) (ht.2 _ hp').le)

lemma curvatures (he : ‖e‖ = 1) (ht : t ∈ chartTimes (Round.times (diag F)) M (L e))
    (hx : x ∈ equator e) :
    spectrum e x (normalCurvature (c₀.r t) x (c₀.g t x)) (k t (c₀.label t x)) := by
  have hm := c₀.pair_mem h.image ht x
  have hs (v : E) (hv : direction e x v) :
      normalAcceleration e (c₀.r t) x (L.symm (N t (c₀.label t x))) v =
        normalCurvature (c₀.r t) x (c₀.g t x) v := by
    refine polar_second_form he hx hv (c₀.angle _ ht _ hx) (c₀.grad_nonneg ht hx)
      ?_ ?_ ?_ ?_ (c₀.grad_sq _ ht _ hx) (c₀.spatial _ ht _ hx)
    · rw [L.symm.norm_map,h.normal _ ht.1]
    · intro z hz
      rw [← L.inner_map_eq_flip]
      exact ((bd _ ht.1).supports _ hm).2 _ (c₀.mem bd h.image ht hz)
    · rw [← L.inner_map_eq_flip,c₀.graph _ ht _ hx,h.orth _ ht.1]
    · rw [← L.inner_map_eq_flip]
      exact ht.2 _ hm
  intro i
  obtain ⟨⟨U,hU,hk⟩,hmin⟩ := c₀.principal _ ht _ hx i
  constructor
  · refine ⟨U,hU,?_⟩
    intro v hv hn
    rw [← hs v ⟨⟨hn,(hU.2 _ hv).1⟩,(hU.2 _ hv).2⟩]
    exact hk v hv hn
  · intro W hW
    obtain ⟨v,hv,hn,hk'⟩ := hmin W hW
    exact ⟨v,hv,hn,hk'.trans_eq (hs _ ⟨⟨hn,(hW.2 _ hv).1⟩,(hW.2 _ hv).2⟩)⟩

variable [FiniteDimensional ℝ E] [CompactSpace X]

theorem equation (hd : 3 ≤ Module.finrank ℝ E)
    (hc : ContinuousOn (Function.uncurry N) (Round.times (diag F) ×ˢ univ))
    (hN : ∀ t ∈ Round.times (diag F), ∀ z, DifferentiableAt ℝ (fun s => N s z) t)
    (he : ‖e‖ = 1) (ht : t ∈ chartTimes (Round.times (diag F)) M (L e))
    (hx : x ∈ equator e) :
    HasDerivAt (fun s => c₀.r s x)
      (- F (k t (c₀.label t x)) * slopeFactor (c₀.r t x) (c₀.g t x)) t := by
  refine h.polar_pde bd ht.1 he hx (c₀.time _ ht _ hx) (hN _ ht.1 _)
    (c₀.graph t ht x hx) ?_ (u := c₀.r t) rfl (c₀.angle _ ht _ hx)
    (fun z hz => c₀.mem bd h.image ht hz) (ht.2 _ (c₀.pair_mem h.image ht x))
    (exists_direction hd e x) (c₀.grad_sq _ ht _ hx) ?_
  · filter_upwards [(open_chartTimes (Round.times_open _) hc h.image (L e)).eventually_mem ht]
      with s hs
    exact c₀.mem bd h.image hs hx
  · exact fun v hv => (c₀.spatial _ ht _ hx v hv).1.self_of_nhds

theorem solution (dim : Module.finrank ℝ E = n+2) (hd : 3 ≤ Module.finrank ℝ E)
    (hc : ContinuousOn (Function.uncurry N) (Round.times (diag F) ×ˢ univ))
    (hN : ∀ t ∈ Round.times (diag F), ∀ z, DifferentiableAt ℝ (fun s => N s z) t)
    (hreg : (∀ t ∈ Round.times (diag F), ∀ z i, 0 < k t z i) ∨ ContDiffOn ℝ 1 F (Ici 0))
    (he : ‖e‖ = 1) (hs : Icc a b ⊆ chartTimes (Round.times (diag F)) M (L e)) :
    ∃ w : Solution F e a b, Represents K L w ∧ w.r = c₀.r := by
  have hsub := prod_mono hs (Subset.refl (equator e))
  let w : Solution F e a b := {
    r := c₀.r
    g := c₀.g
    k := fun s z => k s (c₀.label s z)
    radius := fun _ ht => c₀.angle _ (hs ht)
    rc := c₀.rc.mono hsub
    gc := c₀.gc.mono hsub
    kc := c₀.kc.mono hsub
    pole := he
    dimension := dim
    extension := fun _ ht => c₀.extension _ (hs ht)
    spatial := fun _ ht => c₀.spatial _ (hs ht)
    grad_sq := fun _ ht => c₀.grad_sq _ (hs ht)
    g_nonneg := fun _ ht _ hx => c₀.grad_nonneg (hs ht) hx
    curv := fun _ ht _ hx => c₀.curvatures h bd he (hs ht) hx
    convex := fun _ ht _ _ => h.nonneg _ (hs ht).1 _
    regular := hreg.imp_left fun hpos _ ht _ _ => hpos _ (hs ht).1 _
    pde := fun _ ht _ hx => c₀.equation h bd hd hc hN he (hs ht) hx }
  exact ⟨w,fun _ ht _ hx z => c₀.level h bd (hs ht) hx z,rfl⟩

end PolarChart
end AncientSphere

