module

public import AncientSphere.Coordinates

/-!
# Connectedness of the material hypersurface

At any interior pole, projection along meridians identifies a convex
slice with the equator. For positive hypersurface dimension this
equator is connected.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ}

theorem connected_equator {e : E} (he : ‖e‖ = 1) (hd : 3 ≤ Module.finrank ℝ E) :
    IsConnected (equator e) := by
  let W := (Submodule.span ℝ ({e} : Set E))ᗮ
  have hw : 1 < Module.finrank ℝ W := by
    have h := (Submodule.span ℝ ({e} : Set E)).finrank_add_finrank_orthogonal
    have he' : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    rw [finrank_span_singleton he'] at h
    unfold W
    omega
  have hi : W.subtype '' Metric.sphere (0 : W) 1 = equator e := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨show ‖v‖ = 1 by simpa using hv,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property⟩
    · rintro ⟨hx,hh⟩
      have hm : x ∈ W := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hh
      refine ⟨⟨x,hm⟩,?_,rfl⟩
      simpa using hx
  rw [← hi]
  exact (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hw) (0 : W)
    (show (0:ℝ) ≤ 1 by norm_num)).image W.subtype continuous_subtypeVal.continuousOn

/-- The polar labels on any nonempty time slice exhaust the material space. -/
theorem ClassicalSolution.connected_at (dim : Module.finrank ℝ E = n+2)
    (f : ClassicalSolution F K P N k) {t : ℝ} (ht : t ∈ Round.times (diag F)) :
    ConnectedSpace Y := by
  let L := LinearIsometryEquiv.refl ℝ E
  obtain ⟨e,he,ε,hε,hi⟩ := (f.body _ ht).interior
  have hp : HasPole (normalGraph P N t) e :=
    fun p h => hε.trans_le (hi p.2 ((f.body _ ht).supports p h))
  have hs : t ∈ chartTimes (Round.times (diag F)) (normalGraph P N) (L e) := ⟨ht,hp⟩
  obtain ⟨c⟩ := f.embedded.graph_exists he L
  have hc : ContinuousOn (c.label t) (equator e) :=
    (c.label_continuous f.embedded he).comp (f := fun x => (t,x)) (by fun_prop)
      fun _ hx => ⟨hs,hx⟩
  have hall : c.label t '' equator e = univ := by
    refine eq_univ_of_forall fun y => ?_
    have hh : 0 < ⟪e,N t y⟫ := hp _ ⟨y,rfl⟩
    have h₁ : P t y ≠ e := by
      intro h
      rw [← h,f.tangent _ ht] at hh
      exact lt_irrefl _ hh
    have h₂ : P t y ≠ -e := by
      intro h
      have hh' := f.tangent _ ht y
      rw [h,inner_neg_left] at hh'
      linarith
    obtain ⟨x,hx,r,hr,_,heq⟩ := HeightGraph.to_arc he (f.sphere _ ht y) h₁ h₂
    have hu := f.embedded.unique_angle hs he hx
    have h : c.r t x = r := hu.unique
      ⟨c.angle _ hs _ hx,_,(c.graph _ hs _ hx).symm⟩ ⟨hr,y,heq.symm⟩
    refine ⟨x,hx,f.injective _ ht ?_⟩
    rw [← c.graph _ hs _ hx,h,heq]
    rfl
  have hd : 3 ≤ Module.finrank ℝ E := by have := NeZero.pos n; omega
  rw [connectedSpace_iff_univ,← hall]
  exact (connected_equator he hd).image _ hc

theorem ClassicalSolution.connected (dim : Module.finrank ℝ E = n+2)
    (f : ClassicalSolution F K P N k) (hJ : Round.times (diag F) = Iio 0) :
    ConnectedSpace Y :=
  f.connected_at dim (t := -1) (by rw [hJ]; exact neg_one_lt_zero)

end AncientSphere
