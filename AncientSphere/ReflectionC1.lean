module

public import AncientSphere.Flow

/-!
# Lemma 6.5

The hypothesis is backward C¹ convergence of the nonnegative heights above
the equator. Only the application of Corollary 5.3 to obtain this convergence
uses the bound on the mean curvature.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open AncientSphere.Graph Real

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x : E} {u : ℝ → E → ℝ} {b : ℝ}

/-- The hypothesis on the polar heights in Lemma 6.5, expressed on early
time intervals. The directional derivatives are along unit great circles. -/
def BackwardC1 (J : Set ℝ) (K : ℝ → Set E) (e : E) (u : ℝ → E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T ∈ J, ∀ s ∈ J, s ≤ T →
    e ∈ K s ∧ HeightGraph (K s) e (u s) ∧
    ∀ x ∈ equator e, u s x ∈ Icc 0 ε ∧ ∀ v, direction e x v →
      DifferentiableAt ℝ (along (u s) x v) 0 ∧ |grad (u s) x v| ≤ ε

namespace HeightGraph

variable {D : Set E} {B : Set (E × E)} {w r : E → ℝ}

/-- A graph with height in [0, π/4] bounds a body in the upper hemisphere
with the pole in its interior. -/
theorem hemisphere (hg : HeightGraph D e w) (bd : Body D B) (he : ‖e‖ = 1) (hi : e ∈ D)
    (hw : ∀ x ∈ equator e, w x ∈ Icc 0 (π/4)) :
    e ∈ polar D ∧ ∀ m ∈ polar D, 0 < ⟪e,m⟫ := by
  have him (m : E) (hm : m ∈ polar D) : 0 < ⟪e,m⟫ := by
    apply (hm.2 _ hi).lt_of_ne
    intro hz
    have hme : -m ∈ equator e :=
      ⟨by rw [norm_neg,hm.1],by rw [inner_neg_left,real_inner_comm e m,← hz,neg_zero]⟩
    have hr : π/4 ∈ Ioo (0 : ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
    have hn := hm.2 _ ((hg _ hme _ hr).mpr (by linarith [(hw _ hme).2]))
    rw [arc,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      ← hz,inner_neg_left,inner_self_one hm.1] at hn
    linarith [sin_pos_of_mem_Ioo hr]
  refine ⟨⟨he,?_⟩,him⟩
  have unit (y : E) (hy : ‖y‖ = 1) (hD : y ∈ D) : 0 ≤ ⟪y,e⟫ := by
    by_cases heq : y = e
    · subst y
      rw [inner_self_one he]
      exact zero_le_one
    have hne : y ≠ -e := by
      intro hn
      rw [hn] at hD
      obtain ⟨m,hm⟩ := bd.proper
      have hh := hm.2 _ hD
      rw [inner_neg_left] at hh
      linarith [him m hm]
    obtain ⟨z,hz,r,hr,hcos,hx⟩ := to_arc he hy heq hne
    have hh := (hg z hz r hr).mp (by rwa [hx])
    rw [← hcos]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,hr.1],by linarith [(hw _ hz).1]⟩
  intro z hz
  by_cases h0 : z = 0
  · simp [h0]
  have hp := norm_pos_iff.mpr h0
  have h := unit (‖z‖⁻¹ • z) (by simp [norm_smul,hp.ne']) (bd.scale hz (inv_pos.mpr hp).le)
  rw [real_inner_smul_left] at h
  exact nonneg_of_mul_nonneg_right h (inv_pos.mpr hp)

/-- The meridian endpoint determines the height uniquely. -/
theorem height_eq (hg : HeightGraph D e w)
    (hr : HeightGraph D e (fun x => π/2 - r x))
    (hw : ∀ x ∈ equator e, w x ∈ Icc 0 (π/4))
    (hr' : ∀ x ∈ equator e, r x ∈ Ioo (0 : ℝ) π) :
    ∀ x ∈ equator e, w x = π/2 - r x := by
  intro x hx
  have hb : π/2 - w x ∈ Ioo (0 : ℝ) π :=
    ⟨by linarith [(hw x hx).2,pi_pos],by linarith [(hw x hx).1,pi_pos]⟩
  have h₁ := (hg x hx _ (hr' x hx)).mp ((hr x hx _ (hr' x hx)).mpr (by linarith))
  have h₂ := (hr x hx _ hb).mp ((hg x hx _ hb).mpr le_rfl)
  linarith

theorem grad_height {v : E} (heq : ∀ x ∈ equator e, w x = π/2 - r x)
    (hx : x ∈ equator e) (hv : direction e x v) : |grad w x v| = |grad r x v| := by
  have h : along w x v = (fun s => π/2 - along r x v s) :=
    funext fun s => heq _ (arc_mem hx hv s)
  rw [grad,grad,h,deriv_const_sub,abs_neg]

/-- The lower endpoint in (6.1) and (6.3). -/
theorem height_cutoff (hg : HeightGraph D e w)
    (hs : ∀ x ∈ equator e, w x ≤ π/16) :
    ∀ x ∈ equator e, arc e x (π/4) ∈ D := by
  intro x hx
  exact (hg x hx _ ⟨by positivity,by linarith [pi_pos]⟩).mpr (by linarith [hs x hx,pi_pos])

end HeightGraph

namespace Flow

variable [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X]
  (f : Flow F K M P N k) (hF : Speed F) (dim : Module.finrank ℝ E = n+2)
  (reg : Regular F k)

include f hF dim reg

/-- Start at a time depending on the inclination, as in Proposition 6.4.
Both polar graphs exist up to b, so the comparison applies on the reflected
side of the domain throughout the intervening time interval. -/
theorem propagate_c1 {V : E}
    (h : Nested (Round.times (diag F)) K M) (he : ‖e‖ = 1)
    (hC : BackwardC1 (Round.times (diag F)) K e u)
    (hb : b ∈ Round.times (diag F))
    (hi : ∀ m ∈ polar (K b), 0 < ⟪e,m⟫)
    (hv : ‖V‖ = 1) (htilt : ⟪e,V⟫ < 0)
    {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ π/4) (hcap : ∀ x ∈ equator e, arc e x d ∈ K b)
    (hV : ∀ m ∈ polar (K b), 0 < ⟪mirror V e,m⟫) :
    Reflects (K b) V := by
  let α := -⟪e,V⟫ / (2 * π)
  have ha : 0 < α := div_pos (neg_pos.mpr htilt) (by positivity)
  obtain ⟨T,hT,hsmall⟩ := hC (min (π/4) (α/2)) (by positivity)
  let a := min b T
  have ha' : a ∈ Round.times (diag F) := min_rec (fun _ => hb) (fun _ => hT)
  have hab : a ≤ b := min_le_left _ _
  obtain ⟨hia,hgu,hsize⟩ := hsmall a ha' (min_le_right _ _)
  have hw (x : E) (hx : x ∈ equator e) : u a x ∈ Icc 0 (π/4) :=
    ⟨(hsize x hx).1.1,(hsize x hx).1.2.trans (min_le_left _ _)⟩
  have hhemi := (hgu.hemisphere (h.body _ ha') he hia hw).1
  have hd : 3 ≤ Module.finrank ℝ E := by have := NeZero.pos n; omega
  have hg := f.geometry hF
  have hp (s : ℝ) (hs : s ∈ Round.times (diag F)) (hsb : s ≤ b) :
      HasPole (M s) e := fun _ hq =>
    hi _ (polar_anti (h.nested _ hs _ hb hsb) ((h.body _ hs).supports _ hq))
  have ch : a ∈ chartTimes (Round.times (diag F)) M e := ⟨ha',hp _ ha' hab⟩
  obtain ⟨c⟩ := f.polar_charts e he (LinearIsometryEquiv.refl ℝ E)
  have hgr : HeightGraph (K a) e (fun x => π/2 - c.r a x) := by
    apply HeightGraph.of_cot (f.body _ ha')
    · simp only [sub_sub_cancel]
      exact c.angle _ ch
    · simp only [sub_sub_cancel]
      exact fun _ hx z => c.level hg f.body ch hx z
  have heq := hgu.height_eq hgr hw (c.angle _ ch)
  have hinit (x : E) (hx : x ∈ equator e) : π/2 - c.r a x ∈ Icc 0 (π/4) := by
    rw [← heq x hx]
    exact hw x hx
  have hlip := arc_lipschitz hd (u := c.r a) (e := e) ha.le
    (fun x hx v hv' => (c.spatial _ ch _ hx v hv').1.self_of_nhds)
    (fun x hx v hv' => by
      rw [← HeightGraph.grad_height heq hx hv']
      exact ((hsize x hx).2 v hv').2.trans (min_le_right _ _))
  have hs : Icc a b ⊆ Round.times (diag F) := (convex_times _).ordConnected.out ha' hb
  have hpV (s : ℝ) (hs' : s ∈ Icc a b) : HasPole (M s) (mirror V e) :=
    fun p hq => hV _ (polar_anti (h.nested _ (hs hs') _ hb hs'.2)
      ((h.body _ (hs hs')).supports _ hq))
  obtain ⟨w,hw,hw'⟩ := c.solution hg f.body dim hd f.normal f.normal_time reg he
    (a := a) (b := b) (fun s hz => ⟨hs hz,hp _ (hs hz) hz.2⟩)
  obtain ⟨c'⟩ := f.polar_charts e he (reflecting V hv)
  obtain ⟨u',hu,_⟩ := c'.solution hg f.body dim hd f.normal f.normal_time reg he
    (a := a) (b := b) (fun s hz => ⟨hs hz,hpV s hz⟩)
  have hstart := initial he hv (neg_pos.mpr htilt) le_rfl ha.le le_rfl hab w u' hw hu
    (f.body _ ha') (hp _ ha' hab) (hpV a ⟨le_rfl,hab⟩)
    (by rw [hw']; exact hinit) (by rw [hw']; exact hlip)
  have hlo (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ equator e) : d ≤ w.r t x := by
    have hg : HeightGraph (K t) e (fun x => π/2 - w.r t x) := by
      apply HeightGraph.of_cot (f.body _ (hs ht))
      · simp only [sub_sub_cancel]
        exact w.radius _ ht
      · simp only [sub_sub_cancel]
        exact fun _ hx z => hw t ht _ hx z
    have hmem := h.nested _ (hs ht) _ hb ht.2 (hcap x hx)
    have := (hg x hx d ⟨hd₀,by linarith [pi_pos]⟩).mp hmem
    rwa [sub_sub_cancel] at this
  exact preserve_body hF u' w he hv hd₀ hd₁ hlo htilt hab
    (fun t hz => polar_anti (h.nested _ ha' t (hs hz) hz.1) hhemi) hu hw hstart
    (f.body b hb) (hp _ hb le_rfl)

/-- Lemma 6.5. The final time is independent of the inclination for
0 < δ ≤ π/8. -/
theorem lemma_6_5 (he : ‖e‖ = 1) (hC : BackwardC1 (Round.times (diag F)) K e u) :
    ∃ T ∈ Round.times (diag F), ∀ b ∈ Round.times (diag F), b ≤ T →
      ∀ V : E, ‖V‖ = 1 → ⟪e,V⟫ < 0 → -⟪e,V⟫ ≤ sin (π/8) → Reflects (K b) V := by
  obtain ⟨T,hT,hsmall⟩ := hC (π/16) (by positivity)
  have h := f.nested hF dim ⟨T,hT⟩
  refine ⟨T,hT,?_⟩
  intro b hb hle V hv hneg hangle
  obtain ⟨hi,hg,hs⟩ := hsmall _ hb hle
  have hp := (hg.hemisphere (f.body _ hb) he hi (fun x hx =>
    ⟨(hs x hx).1.1,(hs x hx).1.2.trans (by linarith [pi_pos])⟩)).2
  apply f.propagate_c1 hF dim reg h he hC hb hp hv hneg
    (d := π/4) (by positivity) le_rfl (hg.height_cutoff fun x hx => (hs x hx).1.2)
  apply lemma_6_3_small (f.body _ hb) he (fun p hq => hp _ ((h.body _ hb).supports p hq))
    hv hneg.le hangle hg
  intro x hx
  rw [abs_of_nonneg (hs x hx).1.1]
  exact (hs x hx).1.2

omit reg in
/-- Corollary 5.3 and the identification of the backward limit in Theorem 5.4
give the convergence of the heights required in Lemma 6.5. -/
theorem backward_c1 (hH : BoundedPast F k) (he : e ∈ poles (Round.times (diag F)) K)
    (hlim : limitCone (Round.times (diag F)) K = {x : E | 0 ≤ ⟪x,e⟫})
    (hu : ∀ m ∈ poles (Round.times (diag F)) K, m = e) :
    ∃ u, BackwardC1 (Round.times (diag F)) K e u := by
  obtain ⟨t₀,ht₀,H,hB⟩ := hH
  have h := f.nested hF dim ⟨t₀,ht₀⟩
  have hn := (he _ ht₀).1
  obtain ⟨s,hs,hs'⟩ := h.eventually_in hu (U := {m | 0 < ⟪e,m⟫})
    (isOpen_lt continuous_const (by fun_prop)) (by simp [hn])
  let a := min s t₀
  have ha : a ∈ Round.times (diag F) := min_rec (fun _ => hs) (fun _ => ht₀)
  have hi (t : ℝ) (ht : t ∈ Round.times (diag F)) (hle : t ≤ a) :
      ∀ m ∈ polar (K t), 0 < ⟪e,m⟫ := fun _ hm => hs' _ ht (hle.trans (min_le_left _ _)) hm
  have hc (t : ℝ) (ht : t ∈ Round.times (diag F)) (hle : t ≤ a) :
      t ∈ chartTimes (Round.times (diag F)) M e :=
    ⟨ht,fun _ hp => hi _ ht hle _ ((h.body _ ht).supports _ hp)⟩
  obtain ⟨ε,hε,hmin⟩ := pole_margin (h.body _ ha) (f.compact ha) (hc _ ha le_rfl).2
  obtain ⟨c⟩ := f.polar_charts e hn (LinearIsometryEquiv.refl ℝ E)
  have hg := f.geometry hF
  have hC := c.corollary_5_3 hg h dim ha hn hε hmin
    (H := H) (fun t ht hle => hB _ ht (hle.trans (min_le_right _ _))) (1/2)
    (by constructor <;> norm_num)
  let I := {t : ℝ // t ∈ Round.times (diag F) ∧ t ≤ a}
  let : Nonempty I := ⟨⟨a,ha,le_rfl⟩⟩
  have hU := limit_radius h he hlim ha (hi _ ha le_rfl)
    (r := c.r) (fun t ht hs => c.angle _ (hc t ht hs))
    (fun t ht hs _ hx z => c.level hg f.body (hc t ht hs) hx z)
  let U := fun x => ⨆ t : I, c.r t.val x
  refine ⟨fun t x => π/2 - c.r t x,?_⟩
  intro δ hδ
  obtain ⟨T,hT⟩ := eventually_atBot.1
    ((Metric.tendstoUniformlyOn_iff.mp hC.1 δ hδ).and
      (Metric.tendstoUniformlyOn_iff.mp hC.2.2.1 δ hδ))
  refine ⟨T.val,T.property.1,?_⟩
  intro b hb hle
  have hba := hle.trans T.property.2
  have ch := hc _ hb hba
  refine ⟨(f.body _ hb).closedHull _ (fun p hp => (ch.2 p hp).le),?_,?_⟩
  · apply HeightGraph.of_cot (f.body _ hb)
    · simp only [sub_sub_cancel]
      exact c.angle _ ch
    · simp only [sub_sub_cancel]
      exact fun _ hx z => c.level hg f.body ch hx z
  intro x hx
  obtain ⟨h₀,h₁⟩ := hT (⟨b,hb,hba⟩ : I) hle
  constructor
  · have hh := h₀ x hx
    change dist (⨆ t : I, c.r t.val x) (c.r b x) < δ at hh
    rw [hU _ hx,Real.dist_eq] at hh
    refine ⟨sub_nonneg.mpr ?_,(le_abs_self _).trans hh.le⟩
    rw [← hU _ hx]
    have hbd : BddAbove (range fun t : I => c.r t.val x) := by
      refine ⟨π,?_⟩
      rintro _ ⟨t,rfl⟩
      exact (c.angle _ (hc _ t.property.1 t.property.2) _ hx).2.le
    exact le_ciSup hbd (⟨b,hb,hba⟩ : I)
  · intro v hv
    constructor
    · have hsp := (c.spatial _ ch _ hx v hv).1.self_of_nhds
      exact hsp.const_sub (π/2)
    have hu' : along U x v = fun _ => π/2 := funext fun s => hU _ (arc_mem hx hv s)
    have hh := h₁ (x,v) ⟨hx,hv⟩
    change dist (deriv (along U x v) 0) (grad (c.r b) x v) < δ at hh
    rw [HeightGraph.grad_height (r := c.r b) (fun _ _ => rfl) hx hv]
    simpa [hu',Real.dist_eq] using hh.le

end Flow
end AncientSphere
