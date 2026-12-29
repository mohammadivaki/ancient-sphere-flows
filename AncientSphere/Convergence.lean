module

public import AncientSphere.GraphTaylor

/-!
# Corollary 5.3

Monotonicity gives the unique pointwise limit. Compactness of the equator and
the uniform second derivative estimates upgrade this to convergence of the
graphs in C¹,β for 0 < β < 1. We measure the first derivatives on the entire
round unit tangent bundle, allowing different directions at different points.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {e x v : E} {B : ℝ} {ι : Type*} {u : ι → E → ℝ} {U : E → ℝ}

def directions (e : E) : Set (E × E) :=
  {p | p.1 ∈ equator e ∧ direction e p.1 p.2}

def differential (f : E → ℝ) (p : E × E) := grad f p.1 p.2

def separation (p q : E × E) := ‖p.1 - q.1‖ + ‖p.2 - q.2‖

/-- Uniform convergence of the functions and their first derivatives together
with convergence of the Hölder seminorm of the difference of the derivatives. -/
def ConvergesC1Holder (e : E) (u : ι → E → ℝ) (U : E → ℝ) (l : Filter ι) (β : ℝ) : Prop :=
  TendstoUniformlyOn u U l (equator e) ∧
  (∀ x ∈ equator e, ∀ v, direction e x v → DifferentiableAt ℝ (along U x v) 0) ∧
  TendstoUniformlyOn (fun i => differential (u i)) (differential U) l (directions e) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ p ∈ directions e, ∀ q ∈ directions e,
    |(differential (u i) p - differential U p) - (differential (u i) q - differential U q)| ≤
      ε * separation p q ^ β

variable [LinearOrder ι] [Nonempty ι]

theorem uniform_grad_cauchy (h : ∀ i, C2Bound e (u i) B)
    (hu : TendstoUniformlyOn u U atTop (equator e)) :
    UniformCauchySeqOn (fun i => differential (u i)) atTop (directions e) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hB := (h i).pos
  let a := ε / (4 * B)
  have ha : 0 < a := by unfold a; positivity
  have hae : 4 * B * a = ε := by unfold a; field_simp
  have hδ : 0 < ε * a / 4 := by positivity
  obtain ⟨i₀,hi₀⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn _ hδ
  refine ⟨i₀,?_⟩
  intro j hj k hk p hp
  have hx := hp.1
  have hv := hp.2
  have h₁ := (h j).step_taylor hx hv ha.le
  have h₂ := (h k).step_taylor hx hv ha.le
  have h₃ := hi₀ j hj k hk _ hx
  have h₄ := hi₀ j hj k hk _ (arc_mem hx hv a)
  have he : 4*B*a^2 = ε*a := by linear_combination a * hae
  simp only [Real.dist_eq,differential,abs_lt,abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> apply lt_of_mul_lt_mul_left _ ha.le <;> linarith

theorem uniform_gradient (h : ∀ i, C2Bound e (u i) B)
    (hu : TendstoUniformlyOn u U atTop (equator e)) :
    (∀ x ∈ equator e, ∀ v, direction e x v → DifferentiableAt ℝ (along U x v) 0) ∧
      TendstoUniformlyOn (fun i => differential (u i)) (differential U) atTop (directions e) := by
  have hc := uniform_grad_cauchy h hu
  let D := fun p => limUnder atTop (fun i => differential (u i) p)
  have hD : TendstoUniformlyOn (fun i => differential (u i)) D atTop (directions e) :=
    hc.tendstoUniformlyOn_of_tendsto (fun p hp => (hc.cauchySeq hp).tendsto_limUnder)
  have hD' : ∀ x ∈ equator e, ∀ v, direction e x v → HasDerivAt (along U x v) (D (x,v)) 0 := by
    intro x hx v hv
    let q := fun s => (arc x v s,meridian x v s)
    have hq : ∀ s, q s ∈ directions e := fun _ => ⟨arc_mem hx hv _,meridian_dir hx hv _⟩
    have hc' : TendstoUniformly (fun i s => differential (u i) (q s)) (fun s => D (q s)) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD ε hε] with i hi
      exact fun s => hi _ (hq s)
    have hd := hasDerivAt_of_tendstoUniformly (f := fun i => along (u i) x v)
      (g := along U x v) hc' (Eventually.of_forall fun i s => (h i).along_deriv hx hv s)
      (fun s => hu.tendsto_at (arc_mem hx hv s)) 0
    simpa [q] using hd
  refine ⟨fun _ hx _ hv => (hD' _ hx _ hv).differentiableAt,?_⟩
  apply hc.tendstoUniformlyOn_of_tendsto
  intro p hp
  have he : differential U p = D p := (hD' _ hp.1 _ hp.2).deriv
  rw [he]
  exact hD.tendsto_at hp


variable [FiniteDimensional ℝ E]

/-- Compactness of the uniform polar graph bounds in C¹,β. -/
theorem compactness (hd : 3 ≤ Module.finrank ℝ E) (h : ∀ i, C2Bound e (u i) B)
    (hu : TendstoUniformlyOn u U atTop (equator e)) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    ConvergesC1Holder e u U atTop β := by
  obtain ⟨hreg,hg⟩ := uniform_gradient h hu
  refine ⟨hu,hreg,hg,?_⟩
  have hL : ∀ i, ∀ p ∈ directions e, ∀ q ∈ directions e,
      |differential (u i) p - differential (u i) q| ≤ 63 * B * separation p q :=
    fun i _ hp _ hq => (h i).grad_lipschitz hd hp.1 hp.2 hq.1 hq.2
  have hL' : ∀ p ∈ directions e, ∀ q ∈ directions e,
      |differential U p - differential U q| ≤ 63 * B * separation p q := by
    intro p hp q hq
    exact le_of_tendsto ((hg.tendsto_at hp).sub (hg.tendsto_at hq)).abs
      (Eventually.of_forall fun i => hL i p hp q hq)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hB := (h i).pos
  intro ε hε
  have hb : 0 < 1 - β := sub_pos.mpr hβ.2
  have hsm : Tendsto (fun s : ℝ => (126*B)*s^(1-β)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => (126*B)*s^(1-β)) :=
      continuous_const.mul (Real.continuous_rpow_const hb.le)
    simpa [Real.zero_rpow hb.ne'] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨δ,hδ,hδε⟩ := (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ (126*B)*δ^(1-β) < ε from
    (Eventually.and self_mem_nhdsWithin (hsm.eventually (gt_mem_nhds hε)))).exists
  have hsmall : 0 < ε * δ^β / 2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg _ hsmall] with j hj
  intro p hp q hq
  let d := separation p q
  have hd0 : 0 ≤ d := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases le_total d δ with h₁ | h₂
  · have hnorm := hL j _ hp _ hq
    have hlim := hL' _ hp _ hq
    have he : |(differential (u j) p - differential U p) -
        (differential (u j) q - differential U q)| ≤ 126 * B * d := by
      unfold d
      rw [abs_le] at hnorm hlim ⊢
      constructor <;> linarith
    apply he.trans
    have h₃ : (126*B)*d^(1-β) ≤ ε :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 h₁ hb.le) (by positivity)).trans hδε.le
    have h₄ : d^(1-β)*d^β = d := by
      rcases hd0.eq_or_lt with h0|h0
      · rw [← h0,Real.zero_rpow hb.ne',zero_mul]
      rw [← Real.rpow_add h0,sub_add_cancel,Real.rpow_one]
    have := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hd0 β)
    rwa [mul_assoc,h₄] at this
  · have h₃ := hj _ hp
    have h₄ := hj _ hq
    have h₅ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le h₂ hβ.1.le) hε.le
    rw [Real.dist_eq,abs_lt] at h₃ h₄
    change _ ≤ ε * d ^ β
    rw [abs_le]
    constructor <;> linarith

/-- Pointwise monotonicity fixes the limit uniquely. Compactness of the
equator upgrades pointwise convergence to uniform convergence. -/
theorem uniform_limit (hd : 3 ≤ Module.finrank ℝ E) (h : ∀ i, C2Bound e (u i) B)
    (hm : ∀ x ∈ equator e, Monotone (fun i => u i x))
    (hr : ∀ i, ∀ x ∈ equator e, u i x < π) :
    TendstoUniformlyOn u (fun x => ⨆ i, u i x) atTop (equator e) := by
  let U := fun x => ⨆ i, u i x
  have hlim : ∀ x ∈ equator e, Tendsto (fun i => u i x) atTop (𝓝 (U x)) := by
    intro x hx
    apply tendsto_atTop_ciSup (hm x hx)
    exact ⟨π,forall_mem_range.mpr fun i => (hr i x hx).le⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hB : 0 < B := (h i).pos
  have hc : ∀ i, ContinuousOn (u i) (equator e) := by
    intro j
    apply LipschitzOnWith.continuousOn (K := ⟨2 * B, by positivity⟩)
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    rw [Real.norm_eq_abs]
    exact (h j).lipschitz hd hy hx
  have hU : ContinuousOn U (equator e) := by
    apply LipschitzOnWith.continuousOn (K := ⟨2 * B, by positivity⟩)
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    rw [Real.norm_eq_abs]
    apply le_of_tendsto ((hlim x hx).sub (hlim y hy)).abs
    exact Eventually.of_forall fun j => (h j).lipschitz hd hy hx
  exact Monotone.tendstoUniformlyOn_of_forall_tendsto (compact_equator e) hc hm hU hlim

/-- Corollary 5.3 for a family ordered by its original time variable. -/
theorem corollary_5_3 (hd : 3 ≤ Module.finrank ℝ E) (h : ∀ i, C2Bound e (u i) B)
    (hm : ∀ x ∈ equator e, Antitone (fun i => u i x))
    (hr : ∀ i, ∀ x ∈ equator e, u i x < π) :
    ∀ β ∈ Ioo (0:ℝ) 1, ConvergesC1Holder e u (fun x => ⨆ i, u i x) atBot β := by
  intro β hβ
  let v : ιᵒᵈ → E → ℝ := fun i => u i
  have h' : ∀ i, C2Bound e (v i) B := h
  have hm' : ∀ x ∈ equator e, Monotone (fun i => v i x) := fun x hx => (hm x hx).dual_left
  exact compactness hd h' (uniform_limit hd h' hm' hr) hβ

end AncientSphere.Graph


namespace AncientSphere.Nested

open AncientSphere.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Set ℝ} {M : ℝ → Set (E × E)} {K : ℝ → Set E}
  {e : E} {t₀ ε H : ℝ} {u : ℝ → E → ℝ} {g : ℝ → E → ℝ}

/-- The radius in each fixed direction is nonincreasing under contraction. -/
theorem graph_antitone (h : Nested J K M) (ht₀ : t₀ ∈ J)
    (hε : 0 < ε) (hp : ∀ m ∈ polar (K t₀), ε ≤ ⟪e,m⟫)
    (hr : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, u t x ∈ Ioo (0:ℝ) π)
    (hgraph : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e,
      ∃ m : E, (arc e x (u t x),m) ∈ M t ∧ ⟪arc e x (u t x),m⟫ = 0)
    (x : E) (hx : x ∈ equator e) :
    Antitone (fun t : {t : ℝ // t ∈ J ∧ t ≤ t₀} => u t.val x) := by
  intro s t hst
  obtain ⟨m,hm,hz⟩ := hgraph s s.property.1 s.property.2 x hx
  obtain ⟨n,hn,_⟩ := hgraph t t.property.1 t.property.2 x hx
  have hs := (h.body _ s.property.1).supports _ hm
  have hp' : 0 < ⟪e,m⟫ := hε.trans_le (hp m (polar_anti
    (h.nested _ s.property.1 _ ht₀ s.property.2) hs))
  have hQ : 0 ≤ ⟪arc e x (u t x),m⟫ :=
    hs.2 _ (h.nested _ s.property.1 _ t.property.1 hst ((h.body _ t.property.1).boundary _ hn))
  have hs' := hr s s.property.1 s.property.2 x hx
  have ht' := hr t t.property.1 t.property.2 x hx
  have hc : ⟪meridian e x (u s x),m⟫ < 0 := by
    rw [(pole_components hz).1] at hp'
    by_contra! hbad
    exact hp'.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sin_pos_of_pos_of_lt_pi hs'.1 hs'.2).le) hbad)
  by_contra! hlt
  have hpos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
    (show u t x - u s x < π by linarith [hs'.1, ht'.2])
  have hbad := mul_neg_of_pos_of_neg hpos hc
  rw [sin_sub] at hbad
  rw [arc,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    (pole_components hz).1,(pole_components hz).2] at hQ
  linarith


/-- Corollary 5.3 with the estimates obtained in Lemma 5.2(2). -/
theorem corollary_5_3 [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E)
    (h : Nested J K M) (ht₀ : t₀ ∈ J) (he : ‖e‖ = 1)
    (hε : 0 < ε) (hp : ∀ m ∈ polar (K t₀), ε ≤ ⟪e,m⟫)
    (hr : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, u t x ∈ Ioo (0:ℝ) π)
    (hgraph : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e,
      ∃ m : E, (arc e x (u t x),m) ∈ M t ∧ ⟪arc e x (u t x),m⟫ = 0)
    (hg : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e,
      g t x = ⨆ w : {w // direction e x w}, (grad (u t) x w.val) ^ 2)
    (hd : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, ∀ w, direction e x w →
      (∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ (along (u t) x w) s) ∧
        DifferentiableAt ℝ (deriv (along (u t) x w)) 0)
    (hQ : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, ∀ v, direction e x v →
      normalCurvature (u t) x (g t x) v ∈ Icc 0 H) :
    ∀ β ∈ Ioo (0:ℝ) 1, ConvergesC1Holder e
      (fun t : {t : ℝ // t ∈ J ∧ t ≤ t₀} => u t.val)
      (fun x => ⨆ t : {t : ℝ // t ∈ J ∧ t ≤ t₀}, u t.val x) atBot β := by
  let I := {t : ℝ // t ∈ J ∧ t ≤ t₀}
  have : Nonempty I := ⟨⟨t₀,ht₀,le_rfl⟩⟩
  let B := max ε⁻¹ (hessianBound ε H)
  have hc := h.lemma_5_2_ii ht₀ he hε hp hr hgraph hg
    (fun s hs ht x hx v hv => (hd s hs ht x hx v hv).1.self_of_nhds) hQ
  have hC : ∀ s : I, C2Bound e (u s) B := by
    intro s
    have hs := s.property.1
    have hst := s.property.2
    refine ⟨(inv_pos.mpr hε).trans_le (le_max_left _ _), hd s hs hst,?_,?_⟩
    · intro x hx
      obtain ⟨m,hm,hz⟩ := hgraph s hs hst x hx
      have hn := (h.body _ hs).supports _ hm
      have hmargin := hp m (polar_anti (h.nested _ hs _ ht₀ hst) hn)
      have hmem : ∀ z ∈ equator e, 0 ≤ ⟪arc e z (u s z),m⟫ := by
        intro z hze
        obtain ⟨_,hP,_⟩ := hgraph s hs hst z hze
        exact hn.2 _ ((h.body s hs).boundary _ hP)
      have hne := exists_direction hdim e x
      have hder := normal_component he hx (hr s hs hst x hx) hn.1 hmem hz
        (hε.trans_le hmargin) hne (hg s hs hst x hx)
        (fun v hv => (hd s hs hst x hx v hv).1.self_of_nhds)
      obtain ⟨v,hv⟩ := hne
      obtain ⟨h₁,h₂,h₃,_⟩ := hc s hs hst x hx v hv
      have hsin := hε.trans_le h₁
      have hfac := zero_lt_one.trans_le h₂
      refine ⟨(sin (u s x) * slopeFactor (u s x) (g s x)) • m, ?_, ?_⟩
      · have hnorm : ‖m‖ = 1 := hn.1
        rw [norm_smul,hnorm,mul_one,Real.norm_eq_abs,abs_of_pos (mul_pos hsin hfac)]
        exact (mul_le_of_le_one_left hfac.le (sin_le_one _)).trans (h₃.trans (le_max_left _ _))
      · intro w hw
        have hsp := spatial_contact hx hmem hz hw (hd s hs hst x hx w hw).1.self_of_nhds
        rw [hder] at hsp
        rw [real_inner_smul_right]
        field_simp at hsp
        linarith
    · intro x hx v hv
      exact (hc s hs hst x hx v hv).2.2.2.2.2.trans (le_max_right _ _)
  exact Graph.corollary_5_3 hdim hC (h.graph_antitone ht₀ hε hp hr hgraph)
    (fun s x hx => (hr s s.property.1 s.property.2 x hx).2)

end AncientSphere.Nested

