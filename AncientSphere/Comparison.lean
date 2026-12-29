module

public import AncientSphere.HeightInterval
public import AncientSphere.Maximum

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph

open Real
open scoped NNReal

variable {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → ℝ} {a b : ℝ} {e : E}
variable [FiniteDimensional ℝ E]

/-- At a positive spatial maximum of u − w, (6.3) and (6.4) give
    the strict inequality for the time derivative. -/
theorem contact_bound (h : Speed F) (u w : Solution F e a b)
    {δ : ℝ} (hpos : 0 < δ) (hd : δ ≤ π/4)
    (hlo : ∀ t ∈ Icc a b, ∀ x ∈ equator e, δ ≤ w.r t x)
    (hne : (Icc a b ×ˢ equator e).Nonempty) :
    ∃ Λ : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ equator e, MaxAt u w t x →
      w.r t x < u.r t x → u.r t x ≤ π/2 →
      ∃ d, HasDerivAt (fun s => u.r s x - w.r s x) d t ∧
        d < Λ * (u.r t x - w.r t x) := by
  obtain ⟨B,hB,hb⟩ := height_cylinder u hne hpos hd
  obtain ⟨Λ,_,hΛ⟩ := eq_6_3 h u hne hpos hd
  refine ⟨Λ,?_⟩
  intro t ht x hx hm hwu hu
  have q := hb _ ht _ hx hu
  have hw := hlo _ ht _ hx
  have hdu := hw.trans_lt hwu
  obtain ⟨hφ,hbound⟩ := hΛ t ht x hx
  obtain ⟨hI,h₁⟩ := eq_6_4 hw hwu hφ (hbound hdu)
  have hw' : w.r t x ∈ Icc δ (u.r t x) := hI (left_mem_Icc.mpr hwu.le)
  have h₂ := h.mono (w.convex _ ht _ hx) (q.nonneg hw') (q.contact hm hw')
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (zero_le_one.trans (factor_one (q.sine hw').1 (w.g_nonneg _ ht _ hx)))
  refine ⟨_,(u.pde _ ht _ hx).sub (w.pde _ ht _ hx),?_⟩
  rw [Solution.phi,Solution.phi,q.diagonal hdu.le,hm.grad_eq ht hx] at h₁
  rw [hm.grad_eq ht hx]
  linarith only [h₁,h₃]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- At a positive maximum of the weighted difference in Lemma 6.5,
the left time derivative is nonnegative. The strict inequality obtained
from (6.3) and (6.4) makes it negative. -/
theorem weighted_maximum {D : Set (ℝ × E)} {Λ : ℝ} (hd : IsCompact D)
    (ht : ∀ p ∈ D, p.1 ∈ Icc a b) (v : ℝ → E → ℝ)
    (hc : ContinuousOn (fun p : ℝ × E => v p.1 p.2) D)
    (hi : ∀ x, (a,x) ∈ D → v a x ≤ 0)
    (he : ∀ t ∈ Ioc a b, ∀ x, (t,x) ∈ D → 0 < v t x →
      (∀ y, (t,y) ∈ D → v t y ≤ v t x) →
      (∃ q < t, ∀ s ∈ Icc q t, (s,x) ∈ D) ∧
        ∃ d, HasDerivAt (fun s => v s x) d t ∧ d < Λ * v t x)
    (x : E) (hx : (b,x) ∈ D) : v b x ≤ 0 := by
  by_contra! h
  let B : ℝ × E → ℝ := fun p => exp (-Λ * p.1) * v p.1 p.2
  have hc' : ContinuousOn B D :=
    (continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul hc
  obtain ⟨⟨t,y⟩,hp,hmax⟩ := hd.exists_isMaxOn ⟨(b,x),hx⟩ hc'
  have hv : 0 < v t y :=
    pos_of_mul_pos_right ((mul_pos (exp_pos _) h).trans_le (hmax hx)) (exp_pos (-Λ*t)).le
  have ha : a < t := by
    refine (ht _ hp).1.lt_of_ne ?_
    change a ≠ t
    rintro rfl
    exact hv.not_ge (hi _ hp)
  have hy (z : E) (hz : (t,z) ∈ D) : v t z ≤ v t y :=
    le_of_mul_le_mul_left (hmax hz) (exp_pos (-Λ*t))
  obtain ⟨⟨q,hq,hq'⟩,d,hdv,hlt⟩ := he t ⟨ha,(ht _ hp).2⟩ y hp hv hy
  have hdB : HasDerivAt (fun s => B (s,y))
      (exp (-Λ*t) * (-Λ*1) * v t y + exp (-Λ*t) * d) t :=
    (((hasDerivAt_id' t).const_mul (-Λ)).exp).mul hdv
  have hn := Pinching.derivative_at_maximum hq hdB fun s hs => hmax (hq' s hs)
  linarith only [hn,mul_lt_mul_of_pos_left hlt (exp_pos (-Λ*t))]

/-- Lemma 6.5 on a moving domain. The zero level of φ is the mirror. -/
theorem compare (h : Speed F) (u w : Solution F e a b) {φ : ℝ × E → ℝ}
    {δ : ℝ} (hpos : 0 < δ) (hδ : δ ≤ π/4)
    (hlo : ∀ t ∈ Icc a b, ∀ x ∈ equator e, δ ≤ w.r t x)
    (hc : ContinuousOn φ (Icc a b ×ˢ equator e))
    (hi : ∀ x ∈ equator e, φ (a,x) ≤ 0 → u.r a x ≤ w.r a x)
    (hside : ∀ t ∈ Icc a b, ∀ x ∈ equator e, φ (t,x) = 0 → u.r t x ≤ w.r t x)
    (hu : ∀ t ∈ Icc a b, ∀ x ∈ equator e, φ (t,x) ≤ 0 → u.r t x ≤ π/2)
    (hab : a ≤ b) (x : E) (hx : x ∈ equator e) (hφ : φ (b,x) ≤ 0) : u.r b x ≤ w.r b x := by
  let S := Icc a b ×ˢ equator e
  let D := {p ∈ S | φ p ≤ 0}
  have hs : IsCompact S := isCompact_Icc.prod (compact_equator e)
  have hd : IsCompact D := hs.of_isClosed_subset (hs.isClosed.isClosed_le hc continuousOn_const)
    (fun _ hp => hp.1)
  obtain ⟨Λ,hΛ⟩ := contact_bound h u w hpos hδ hlo ⟨(b,x),⟨hab,le_rfl⟩,hx⟩
  apply sub_nonpos.mp
  refine weighted_maximum (a := a) (b := b) (Λ := Λ) hd
    (fun _ hp => hp.1.1) (fun t y => u.r t y - w.r t y)
    ((u.rc.sub w.rc).mono fun _ hp => hp.1)
    (fun y hy => sub_nonpos.mpr (hi y hy.1.2 hy.2)) ?_ x ⟨⟨⟨hab,le_rfl⟩,hx⟩,hφ⟩
  intro t ht y hy hpos hmax
  have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2⟩
  have hy' : y ∈ equator e := hy.1.2
  have hlt : φ (t,y) < 0 := hy.2.lt_of_ne (by
    intro heq
    exact hpos.not_ge (sub_nonpos.mpr (hside _ ht' _ hy' heq)))
  have hloc : ∀ᶠ p in 𝓝[S] (t,y), φ p < 0 := (hc _ hy.1).eventually (gt_mem_nhds hlt)
  have hxlim : Tendsto (fun z => (t,z)) (𝓝[equator e] y) (𝓝[S] (t,y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousWithinAt,
      mem_of_superset self_mem_nhdsWithin fun z hz => ⟨ht',hz⟩⟩
  have hm : MaxAt u w t y := by
    filter_upwards [hxlim.eventually hloc,self_mem_nhdsWithin] with z hz hze
    exact hmax z ⟨⟨ht',hze⟩,le_of_lt hz⟩
  refine ⟨?_,hΛ t ht' y hy' hm (sub_pos.mp hpos) (hu _ ht' _ hy' hy.2)⟩
  have htlim : Tendsto (fun s => (s,y)) (𝓝[≤] t) (𝓝[S] (t,y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousWithinAt,?_⟩
    filter_upwards [Ioc_mem_nhdsLE ht.1] with s hs'
    exact ⟨⟨hs'.1.le,hs'.2.trans ht.2⟩,hy'⟩
  have hd' : ∀ᶠ s in 𝓝[≤] t, (s,y) ∈ D := by
    filter_upwards [htlim.eventually hloc,htlim.eventually self_mem_nhdsWithin] with s hs' hs''
    exact ⟨hs'',le_of_lt hs'⟩
  obtain ⟨c,hc',hct⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp hd'
  obtain ⟨q,hq,hqt⟩ := exists_between hc'
  exact ⟨q,hqt,fun z hz => hct ⟨hq.trans_le hz.1,hz.2⟩⟩

end Graph
end AncientSphere

