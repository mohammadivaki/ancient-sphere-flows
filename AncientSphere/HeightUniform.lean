module

public import AncientSphere.HeightControl
public import AncientSphere.CylinderBounds
public import AncientSphere.MixedCompact
public import AncientSphere.HeightMeanValue

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph
open Real
variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a b d B t y z : ℝ} {e x : E}
  {u : Solution F e a b} [FiniteDimensional ℝ E]

variable [NeZero n] {C : ℝ}

theorem height_control (u : Solution F e a b)
    (hne : (Icc a b ×ˢ equator e).Nonempty) (hd : 0 < d) (hd' : d ≤ π/4) :
    ∃ C : ℝ, HeightControl u d C := by
  obtain ⟨l,r,M,hl,hl',hr',hr,hM,h⟩ := u.cylinder_bounds hne hd hd'
  obtain ⟨c,hc,hm⟩ := mixed_compact hl hr (hl'.trans hr') hM
  refine ⟨c,hd,hc,?_⟩
  intro t ht x hx v hv y hy z hz
  obtain ⟨hu,hg,hv'⟩ := h t ht x hx
  exact hm _ hu _ hg _ (hv' _ hv).1 _ (hv' _ hv).2 _
    ⟨hl'.trans hy.1,hy.2⟩ _ ⟨hl'.trans hz.1,hz.2⟩

namespace HeightControl

variable (q : HeightControl u d C)
include q

theorem box (hne : (Icc a b ×ˢ equator e).Nonempty) :
    ∃ A : ℝ, 0 ≤ A ∧ A ≤ C ∧ (0 < A ∨ ContDiffOn ℝ 1 F (Ici 0)) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ equator e, ∀ y ∈ Icc d (u.r t x),
        u.mixedK t x y ∈ Icc (fun _ => A) (fun _ => C) := by
  rcases u.regular with hpos|hr
  · obtain ⟨c,hc,h⟩ := u.cylinder_strict hne hpos
    have hc' := lt_min (div_pos hc q.pos) q.pos
    refine ⟨_,hc'.le,min_le_right _ _,Or.inl hc',?_⟩
    intro t ht x hx z hz
    refine ⟨?_,fun i => (q.range ht hx hz i).2⟩
    intro i
    have hs := q.spectral ht hx hz i
    obtain ⟨U,hU,hk⟩ := hs.1
    obtain ⟨v,hv,hn,_⟩ := hs.2 U hU
    have hdir : direction e x v := ⟨⟨hn,(hU.2 _ hv).1⟩,(hU.2 _ hv).2⟩
    refine (min_le_left _ _).trans ((div_le_iff₀ q.pos).mpr ?_)
    rw [mul_comm]
    exact (h _ ht _ hx v hdir).trans
      ((q.bound _ ht _ hx v hdir _ hz _ hz).2.1.trans
        (mul_le_mul_of_nonneg_left (hk _ hv hn) q.pos.le))
  · exact ⟨0,le_rfl,q.pos.le,Or.inr hr,fun _ ht _ hx _ hy =>
      ⟨q.nonneg ht hx hy,fun i => (q.range ht hx hy i).2⟩⟩

theorem phi_bound (h : Speed F) (hne : (Icc a b ×ˢ equator e).Nonempty) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc a b, ∀ x ∈ equator e,
      ∀ y ∈ Icc d (u.r t x), ∀ z ∈ Icc d (u.r t x), y ≤ z →
        |u.phi t x z - u.phi t x y| ≤ L * (z-y) := by
  obtain ⟨A,hA,hAC,hr,hW⟩ := q.box hne
  let W : Set (Fin n → ℝ) := Icc (fun _ => A) (fun _ => C)
  have hw (v : Fin n → ℝ) (hv : v ∈ W) : 0 ≤ v := fun i => hA.trans (hv.1 i)
  have hreg : (∀ v ∈ W, ∀ i, 0 < v i) ∨ ContDiffOn ℝ 1 F (Ici 0) :=
    hr.imp_left fun hp _ hv i => hp.trans_le (hv.1 i)
  have hne' : W.Nonempty := ⟨fun _ => A,le_rfl,fun _ => hAC⟩
  obtain ⟨L,K,hK,_,hF,hL⟩ := h.compact_lipschitz (show IsCompact W from isCompact_Icc)
    hne' continuous_id.continuousOn hw hreg
  have hc := q.pos
  refine ⟨L*C*C + K*C,by positivity,?_⟩
  intro t ht x hx y hy z hz hyz
  let f := fun s => F (u.mixedK t x s)
  let v := fun s => slopeFactor s (u.g t x)
  have hf : |f y| ≤ K := by
    rw [abs_of_nonneg (h.nonneg (q.nonneg ht hx hy))]
    exact hF _ (hW _ ht _ hx _ hy)
  have hv : |v z| ≤ C := by
    have hh := sin_pos_of_pos_of_lt_pi (q.lower.trans_le hz.1)
      (hz.2.trans_lt (u.radius t ht x hx).2)
    rw [abs_of_nonneg (zero_le_one.trans (factor_one hh (u.g_nonneg _ ht _ hx)))]
    exact (q.factors ht hx hz hz).1
  have hv' : |v z - v y| ≤ C * |z-y| := (q.factors ht hx hz hy).2
  have hf' : |f z - f y| ≤ L * (C * |z-y|) := by
    have h₁ := hL _ (hW t ht x hx z hz) _ (hW t ht x hx y hy) _
      (mul_nonneg hc.le (abs_nonneg _)) (q.compare ht hx hz hy)
    have h₂ := hL _ (hW t ht x hx y hy) _ (hW t ht x hx z hz) _
      (mul_nonneg hc.le (abs_nonneg _)) (q.compare ht hx hy hz)
    rw [abs_sub_comm] at h₂
    simp only [id_eq] at h₁ h₂
    unfold f
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  have he : u.phi t x z - u.phi t x y = (f y - f z) * v z + f y * (v y - v z) := by
    change -f z * v z - -f y * v y = _
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm (f y),abs_sub_comm (v y)]
  refine (add_le_add (mul_le_mul hf' hv (abs_nonneg _) (by positivity))
    (mul_le_mul hf hv' (abs_nonneg _) hK)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hyz)]
  exact le_of_eq (by ring)
end HeightControl
end Graph
end AncientSphere
