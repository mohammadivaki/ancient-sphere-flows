module

public import AncientSphere.Variation
public import AncientSphere.Pinching

/-!
# Evolution in a principal frame

Lemma 2.1 of Bryan, Ivaki and Scheuer. The two forms are differentiated in
local coordinates. No derivatives of ordered eigenvalues are taken.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Variation

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {W : V → A} {G : A → ℝ} {x : V}

/-- Chain rule for the speed along a variation of both forms. -/
theorem d_comp (v : V) (hG : DifferentiableAt ℝ G (W x)) (hW : DifferentiableAt ℝ W x) :
    D v (G ∘ W) x = D (D v W x) G (W x) := by
  rw [D,fderiv_comp _ hG hW]
  rfl

theorem d2_comp (v : V) (hG : Smooth G (W x)) (hW : Smooth W x) :
    D2 v (G ∘ W) x = D2 (D v W x) G (W x) + D (D2 v W x) G (W x) := by
  have he : D v (G ∘ W) =ᶠ[𝓝 x] fun z => fderiv ℝ G (W z) (D v W z) := by
    filter_upwards [hW,hW.diff.continuousAt.eventually hG] with z hw hg
    exact d_comp _ (hg.differentiableAt (by simp)) (hw.differentiableAt (by simp))
  have hd := (hG.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he' : D2 (D v W x) G (W x) =
      fderiv ℝ (fderiv ℝ G) (W x) (D v W x) (D v W x) := by
    unfold D2 D
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [D2,D_congr _ he,he',add_comm]
  change fderiv ℝ (fun z => (fderiv ℝ G ∘ W) z (D v W z)) x v = _
  rw [fderiv_clm_apply (hd.comp x hW.diff) (hW.d v).diff,fderiv_comp _ hd hW.diff]
  rfl

/-- Differentiate a fixed entry of a matrix-valued function. -/
theorem d_entry {ι : Type*} [Fintype ι] {M : V → ι → ℝ} (v : V) (i : ι)
    (hM : Smooth M x) : D v M x i = D v (fun z => M z i) x := by
  rw [D,D,fderiv_apply hM.diff]
  rfl

theorem d2_entry {ι : Type*} [Fintype ι] {M : V → ι → ℝ} (v : V) (i : ι)
    (hM : Smooth M x) : D2 v M x i = D2 v (fun z => M z i) x := by
  rw [D2,d_entry v i (hM.d v)]
  apply D_congr
  filter_upwards [hM] with z hz
  rw [D,D,fderiv_apply (hz.differentiableAt (by simp))]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

abbrev Forms (n : ℕ) := Bool × Fin n × Fin n → ℝ

/-- The second fundamental form and the metric in the coordinate basis. -/
def forms (X N : V → E) (v : Fin n → V) (x : V) : Forms n
  | (true,i,j) => ⟪N x,D (v i) (D (v j) X) x⟫
  | (false,i,j) => ⟪D (v i) X x,D (v j) X x⟫

namespace Frame

variable {X N : V → E} {T : V} {v : Fin n → V} {f : V → ℝ} {k : Fin n → ℝ}
    {h : Fin n → V → ℝ} (H : Frame X N x T v f k h)
include H

theorem smooth_forms : Smooth (forms X N v) x := by
  have he (i : Bool × Fin n × Fin n) : Smooth (fun z => forms X N v z i) x := by
    rcases i with ⟨_|_,i,j⟩
    · exact smooth_inner (H.smoothX.d _) (H.smoothX.d _)
    · exact smooth_inner H.smoothN ((H.smoothX.d _).d _)
  filter_upwards [eventually_all.mpr he] with z hz
  exact contDiffAt_pi.mpr hz

theorem metric_spatial (i j l : Fin n) :
    D (v l) (forms X N v) x (false,i,j) = 0 := by
  rw [d_entry _ _ H.smooth_forms]
  change D (v l) (fun z => ⟪D (v i) X z,D (v j) X z⟫) x = 0
  rw [d_inner _ (H.smoothX.d _).diff (H.smoothX.d _).diff,H.gauss,H.gauss]
  have hz (i) : ⟪X x,D (v i) X x⟫ = 0 := (real_inner_comm _ _).trans (H.radial_tangent i)
  have hn (i) : ⟪N x,D (v i) X x⟫ = 0 := (real_inner_comm _ _).trans (H.tangent i)
  split_ifs <;> simp [inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,H.tangent,hz,hn,H.radial_tangent]


theorem diagonal_time (i : Fin n) :
    D T (forms X N v) x (true,i,i) - k i * D T (forms X N v) x (false,i,i) =
      D T (h i) x := by
  rw [d_entry _ _ H.smooth_forms,d_entry _ (false,i,i) H.smooth_forms]
  change D T (fun z => ⟪N z,D2 (v i) X z⟫) x -
    k i * D T (fun z => ⟪D (v i) X z,D (v i) X z⟫) x = _
  rw [H.form_time,H.metric_time,H.shape_time]
  ring

theorem diagonal_spatial (i j : Fin n) :
    D2 (v j) (forms X N v) x (true,i,i) - k i * D2 (v j) (forms X N v) x (false,i,i) =
      D2 (v j) (h i) x := by
  let g := fun z => ⟪D (v i) X z,D (v i) X z⟫
  have hg := smooth_inner (H.smoothX.d (v i)) (H.smoothX.d (v i))
  have he : (fun z => ⟪N z,D2 (v i) X z⟫) =ᶠ[𝓝 x] fun z => h i z • g z := H.rayleigh i
  have h0 := H.metric_spatial i i j
  rw [d_entry _ _ H.smooth_forms] at h0
  change D (v j) g x = 0 at h0
  rw [d2_entry _ _ H.smooth_forms,d2_entry _ (false,i,i) H.smooth_forms]
  change D2 (v j) (fun z => ⟪N z,D2 (v i) X z⟫) x - k i * D2 (v j) g x = _
  rw [D2_congr _ he,d2_smul _ (H.smoothH i) hg,H.norm_tangent,H.principal,
    smul_eq_mul,smul_eq_mul,smul_eq_mul]
  change D2 (v j) (h i) x * 1 + 2 * D (v j) (h i) x * D (v j) g x +
    k i * D2 (v j) g x - k i * D2 (v j) g x = _
  rw [h0]
  ring

end Frame

variable {X N : V → E} {T : V} {v : Fin n → V} {f : V → ℝ} {k : Fin n → ℝ}
    {h : Fin n → V → ℝ} {a : Fin n → ℝ} {S : Forms n → ℝ}

/-- The smooth spectral representation of the speed on pairs of forms.
The linearization is stated in a principal orthonormal frame. -/
structure Spectral (X N : V → E) (x : V) (v : Fin n → V) (f : V → ℝ)
    (k a : Fin n → ℝ) (S : Forms n → ℝ) : Prop where
  smooth : Smooth S (forms X N v x)
  represent : f =ᶠ[𝓝 x] S ∘ forms X N v
  linearization : ∀ U, D U S (forms X N v x) =
    ∑ i, a i * (U (true,i,i) - k i * U (false,i,i))

def hessianTerm (X N : V → E) (x : V) (v : Fin n → V) (S : Forms n → ℝ) (j : Fin n) :=
  D2 (D (v j) (forms X N v) x) S (forms X N v x)

def boxAt (a : Fin n → ℝ) (v : Fin n → V) (f : V → ℝ) (x : V) :=
  ∑ i, a i * D2 (v i) f x


variable (H : Frame X N x T v f k h) (L : Spectral X N x v f k a S)
include H L

/-- Chain rule for the covariant Hessian of the speed at a normal
coordinate centre. The first derivative of the metric vanishes there. -/
theorem speed_hessian (j : Fin n) :
    D2 (v j) f x = hessianTerm X N x v S j +
      ∑ i, a i * D2 (v j) (h i) x := by
  rw [D2_congr _ L.represent,d2_comp _ L.smooth H.smooth_forms,L.linearization]
  simp only [H.diagonal_spatial,hessianTerm]

/-- Lemma 2.1, equation (2.1) in a principal direction. -/
theorem eq_2_1 (j : Fin n) :
    D T (h j) x = boxAt a v (h j) x + (∑ i, a i * k i ^ 2) * k j -
      ((∑ i, a i * k i) - f x) * k j ^ 2 + hessianTerm X N x v S j +
      (f x + ∑ i, a i * k i) - (∑ i, a i) * k j := by
  have hc : ∑ i, a i * D2 (v j) (h i) x = boxAt a v (h j) x +
      (∑ i, a i * k i ^ 2) * k j - (∑ i, a i * k i) * k j ^ 2 +
      (∑ i, a i * k i) - (∑ i, a i) * k j := by
    unfold boxAt
    simp only [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [H.commutation i j]
    ring
  rw [H.shape_time,speed_hessian H L,hc]
  ring

/-- Lemma 2.1, equation (2.2). -/
theorem eq_2_2 :
    D T f x = boxAt a v f x + f x * (∑ i, a i * k i ^ 2) + f x * ∑ i, a i := by
  rw [D_congr _ L.represent,d_comp _ L.smooth.diff H.smooth_forms.diff,L.linearization]
  unfold boxAt
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [H.diagonal_time,H.shape_time]
  ring


omit H L

open AncientSphere.Pinching

theorem line_derivative {r : ℝ} (u : V) {q : V → ℝ} (hq : DifferentiableAt ℝ q x) :
    HasDerivAt (fun z : ℝ => q (x + (z-r) • u)) (D u q x) r := by
  let l := fun z : ℝ => x + (z-r) • u
  have he : l r = x := by simp [l]
  have hl : HasDerivAt l u r := by
    simpa [l] using (((hasDerivAt_id' r).sub_const r).smul_const u).const_add x
  have h := hq.hasFDerivAt.comp_hasDerivAt_of_eq r hl he.symm
  exact h

theorem line_second (u : V) {q : V → ℝ} (hq : Smooth q x)
    {r : ℝ → ℝ} (hr : r =ᶠ[𝓝 0] fun z : ℝ => q (x + z • u)) :
    TwiceAtZero r ∧ deriv (deriv r) 0 = D2 u q x := by
  let l := fun z : ℝ => x + z • u
  have hl (z) : HasDerivAt l u z := by
    simpa [l] using ((hasDerivAt_id' z).smul_const u).const_add x
  have ht : Tendsto l (𝓝 0) (𝓝 x) := by simpa [l] using (hl 0).continuousAt.tendsto
  have he : ∀ᶠ z in 𝓝 (0 : ℝ), HasDerivAt r (D u q (l z)) z := by
    filter_upwards [ht.eventually hq,hr.eventuallyEq_nhds] with z hz hr'
    exact (((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z (hl z))
      ).congr_of_eventuallyEq hr'
  have hd : HasDerivAt (deriv r) (D2 u q x) 0 := by
    refine (line_derivative (r := 0) u (hq.d u).diff).congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    rw [sub_zero]
    exact hz.deriv
  exact ⟨⟨he.mono fun _ h => h.differentiableAt,hd.differentiableAt⟩,hd.deriv⟩

/-- Differentiate the restriction of the speed to the straight line in
the direction of the spatial derivative of the shape operator. -/
theorem signed_line_second (u : V) {q : V → ℝ} (hq : Smooth q x) (σ : ℝ) :
    HasDerivAt (deriv (fun z : ℝ => σ * q (x + z • u))) (σ * D2 u q x) 0 := by
  obtain ⟨h,h'⟩ := line_second u hq EventuallyEq.rfl
  rw [← h']
  refine (h.diff'.hasDerivAt.const_mul σ).congr_of_eventuallyEq ?_
  filter_upwards [h.diff] with z hz
  exact (hz.hasDerivAt.const_mul σ).deriv


def diagForm (v : Fin n → ℝ) : Forms n
  | (true,i,j) => if i = j then v i else 0
  | (false,_,_) => 0

/-- Compatibility with the scalar speed on diagonal forms. -/
theorem Spectral.scalar_derivative (L : Spectral X N x v f k a S)
    {F : (Fin n → ℝ) → ℝ} (u : Fin n → ℝ)
    (hdiag : ∀ᶠ z : ℝ in 𝓝 0, F (k + z • u) = S (forms X N v x + z • diagForm u)) :
    HasDerivAt (fun z : ℝ => F (k + z • u)) (∑ i, a i * u i) 0 := by
  have hd := line_derivative (r := 0) (diagForm u) L.smooth.diff
  rw [L.linearization] at hd
  simp only [diagForm,ite_true,mul_zero,sub_zero] at hd
  exact hd.congr_of_eventuallyEq hdiag

variable {Y : Type*} {σ : ℝ} {F : (Fin n → ℝ) → ℝ}
    {κ : ℝ → Y → Fin n → ℝ} {r : ℝ → Y → ℝ} {t : ℝ} {y : Y}

/-- Local geometric data at a principal direction on the unit tangent
bundle. The two time and space restrictions identify the same normal
curvature in the chart and on the bundle. Convexity or concavity of
the spectral speed is required only with the metric fixed. -/
structure PrincipalJet (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) (F : (Fin n → ℝ) → ℝ)
    (κ : ℝ → Y → Fin n → ℝ) (r : ℝ → Y → ℝ) (t : ℝ) (y : Y) where
  X : V → E
  N : V → E
  x : V
  T : V
  v : Fin n → V
  f : V → ℝ
  h : Fin n → V → ℝ
  a : Fin n → ℝ
  S : Forms n → ℝ
  j : Fin n
  γ : Fin n → ℝ → Y
  center : ∀ i, γ i 0 = y
  frame : Frame X N x T v f (κ t y) h
  speed : Spectral X N x v f (κ t y) a S
  elliptic : ∀ i, 0 ≤ a i
  diagonal : ∀ u, ∀ᶠ z : ℝ in 𝓝 0,
    F (κ t y + z • u) = S (forms X N v x + z • diagForm u)
  convex : ∀ U : Forms n, (∀ i l, U (false,i,l) = 0) →
    ∃ c : ℝ, 0 < c ∧ ConvexOn ℝ (Ioo (-c) c) (fun z : ℝ => σ * S (forms X N v x + z • U)) ∧
      ∀ z ∈ Ioo (-c) c, DifferentiableAt ℝ (fun z : ℝ => σ * S (forms X N v x + z • U)) z
  timeH : (fun s => r s y) =ᶠ[𝓝 t] fun s => h j (x + (s-t) • T)
  timeF : (fun s => F (κ s y)) =ᶠ[𝓝 t] fun s => f (x + (s-t) • T)
  spaceH : ∀ i, (fun z => r t (γ i z)) =ᶠ[𝓝 0] fun z => h j (x + z • v i)
  spaceF : ∀ i, (fun z => F (κ t (γ i z))) =ᶠ[𝓝 0] fun z => f (x + z • v i)


/-- Lemma 2.1 gives both evolution equations required at an extremum in
the proof of Theorem 4.1. In particular neither equation is an assumption
on the local chart data. -/
theorem PrincipalJet.evolution (P : PrincipalJet V E σ F κ r t y) :
    Nonempty (EvolutionAt σ F κ r t y) := by
  let W := forms P.X P.N P.v
  let U := D (P.v P.j) W P.x
  obtain ⟨c,hc,hcv,hs⟩ := P.convex U (fun i l => P.frame.metric_spatial i l P.j)
  have heH (i) := line_second (P.v i) (P.frame.smoothH P.j) (P.spaceH i)
  have heF (i) := line_second (P.v i) P.frame.smoothF (P.spaceF i)
  have hboxH : box P.a P.γ (r t) = boxAt P.a P.v (P.h P.j) P.x :=
    Finset.sum_congr rfl fun i _ => congrArg (P.a i * ·) (heH i).2
  have hboxF : box P.a P.γ (fun z => F (κ t z)) = boxAt P.a P.v P.f P.x :=
    Finset.sum_congr rfl fun i _ => congrArg (P.a i * ·) (heF i).2
  have hf : F (κ t y) = P.f P.x := by simpa using P.timeF.eq_of_nhds
  have hh : r t y = κ t y P.j := by simpa [P.frame.principal] using P.timeH.eq_of_nhds
  refine ⟨⟨P.a,P.elliptic,P.γ,P.center,fun i => (heH i).1,fun i => (heF i).1,
    ∑ i, P.a i * κ t y i ^ 2,∑ i, P.a i,∑ i, P.a i * κ t y i,
    hessianTerm P.X P.N P.x P.v P.S P.j,?_,?_,
    (fun z => σ * P.S (W P.x + z • U)),c,hc,hcv,hs,?_,?_,?_⟩⟩
  · simpa using P.speed.scalar_derivative (F := F) 1 (P.diagonal 1)
  · exact P.speed.scalar_derivative (F := F) _ (P.diagonal _)
  · exact signed_line_second U P.speed.smooth σ
  · rw [hboxH,hf,hh,← eq_2_1 P.frame P.speed P.j]
    exact (line_derivative P.T (P.frame.smoothH P.j).diff).congr_of_eventuallyEq P.timeH
  · rw [hboxF,hf,← eq_2_2 P.frame P.speed]
    exact (line_derivative P.T P.frame.smoothF.diff).congr_of_eventuallyEq P.timeF

end AncientSphere.Variation



namespace AncientSphere

open Pinching Variation

variable {V E X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
    {n : ℕ} [NeZero n] {P N : Y → E}

/-- Theorem 4.1 starting with the smooth local geometric data of (1.1).
Equation (2.1) and equation (2.2) follow from Lemma 2.1 in the chart. -/
theorem theorem_4_1 (hn : 2 ≤ n) {σ : ℝ} {F : (Fin n → ℝ) → ℝ}
    (H : NormalizedSpeed σ F)
    {k : ℝ → X → Fin n → ℝ} {h : ℝ → X → ℝ}
    (hk : ∀ t < 0, ∀ x i, 0 < k t x i) (hh : ∀ t < 0, ∀ x, 0 ≤ h t x)
    (hH : ∀ t < 0, ∀ x, h t x ≤ ∑ i, k t x i)
    (hdir : ∀ t < 0, ∀ x i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : σ = -1 → ∀ t < 0, ∀ x, ∑ i, k t x i ≤ c * F (k t x))
    (hcont : ContinuousOn (fun p : ℝ × X => error σ F k h p.1 p.2) (Iio 0 ×ˢ Set.univ))
    (he : ∀ t < 0, ∀ x, (∀ y, error σ F k h t y ≤ error σ F k h t x) →
      Nonempty (PrincipalJet V E σ F k h t x))
    {t : ℝ} (ht : t < 0) (lift : Y → X)
    (hchart : PrincipalCharts P N (k t ∘ lift)) (hclosed : ClosedBoundary P N) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c ∈ Ico (0 : ℝ) 1,
      Set.range P = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c} :=
  Pinching.theorem_4_1 hn H hk hh hH hdir hc hb hcont
    (fun s hs z hz => (he s hs z hz).some.evolution) ht lift hchart hclosed

end AncientSphere

