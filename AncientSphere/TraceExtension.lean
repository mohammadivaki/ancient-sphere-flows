module

public import AncientSphere.Homogeneous

/-!
# Regularity at the boundary of the curvature cone

Remark 4.3 assumes C¹ regularity on the closed cone. A one-homogeneous
speed differentiable at the origin agrees with its differential on the
cone. By symmetry and normalization this differential is the trace.
This supplies the smooth extension used in the evolution equations.
The proof of strict convexity still uses the strong maximum principle
and the reaction term in Lemma 2.1.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.TraceExtension

open Pinching Variation Variation.Spectrum

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {k : Fin n → ℝ}

def cone (n : ℕ) := {k : Fin n → ℝ | ∀ i, 0 ≤ k i}
def mean (k : Fin n → ℝ) := ∑ i, k i

/-- Differentiate the homogeneous identity along a ray in the cone. -/
theorem ray (H : NormalizedSpeed 1 F) (h0 : F 0 = 0)
    (hc : ContDiffOn ℝ 1 F (cone n)) (hk : ∀ i, 0 < k i) :
    fderivWithin ℝ F (cone n) 0 k = F k := by
  have hd := (hc.differentiableOn one_ne_zero _ (show (0 : Fin n → ℝ) ∈ cone n
    from fun _ => le_rfl)).hasFDerivWithinAt
  have hl : HasDerivWithinAt (fun z : ℝ => z • k) k (Ici 0) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const k).hasDerivWithinAt (s := Ici 0)
  have he := hd.comp_hasDerivWithinAt_of_eq 0 hl
    (fun z hz i => mul_nonneg hz (hk i).le) (zero_smul _ _).symm
  have hf : HasDerivWithinAt (F ∘ fun z : ℝ => z • k) (F k) (Ici 0) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (F k)).hasDerivWithinAt (s := Ici 0)
    rw [one_mul] at hh
    refine hh.congr ?_ (by simp [h0])
    intro z hz
    rcases (show 0 ≤ z from hz).eq_or_lt with rfl|hz'
    · simp [h0]
    exact H.homogeneous k hk z hz'
  exact (uniqueDiffWithinAt_Ici _).eq_deriv _ he hf

theorem on_interior [NeZero n] (H : NormalizedSpeed 1 F) (h0 : F 0 = 0)
    (hc : ContDiffOn ℝ 1 F (cone n)) (hk : ∀ i, 0 < k i) :
    F k = mean k := by
  let L := fderivWithin ℝ F (cone n) 0
  let p : Fin n → (Fin n → ℝ) := fun j => k ∘ Equiv.addRight j
  have hsum : ∑ j : Fin n, p j = (mean k) • (1 : Fin n → ℝ) := by
    ext i
    simp only [Finset.sum_apply,p,Function.comp_apply,Equiv.coe_addRight,
      Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    exact Equiv.sum_comp (Equiv.addLeft i) k
  have hp (j) : L (p j) = F k :=
    (ray H h0 hc (k := p j) (fun i => hk _)).trans (H.symmetric k hk (Equiv.addRight j))
  have h1 : L 1 = n := (ray H h0 hc (k := 1) (fun _ => one_pos)).trans H.one
  have hh := congrArg L hsum
  rw [map_sum,map_smul,h1,smul_eq_mul] at hh
  simp only [hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [mul_comm (mean k)] at hh
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0) hh

theorem on_cone [NeZero n] (H : NormalizedSpeed 1 F) (h0 : F 0 = 0)
    (hc : ContDiffOn ℝ 1 F (cone n)) (hk : ∀ i, 0 ≤ k i) :
    F k = mean k := by
  let l := fun z : ℝ => k + z • (1 : Fin n → ℝ)
  have ht : Tendsto l (𝓝[>] 0) (𝓝 k) := by
    have h : Continuous l := by unfold l; fun_prop
    simpa [l] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos (z : ℝ) (hz : 0 < z) : ∀ i, 0 < l z i := by
    intro i
    simpa [l] using add_pos_of_nonneg_of_pos (hk i) hz
  have htc : Tendsto l (𝓝[>] 0) (𝓝[cone n] k) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun i => (hpos z hz i).le
  have hm : Continuous (mean (n := n)) := by unfold mean; fun_prop
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hc.continuousOn k hk).tendsto.comp htc) ((hm.tendsto k).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact on_interior H h0 hc (hpos z hz)

theorem normalized [NeZero n] : NormalizedSpeed 1 (mean (n := n)) where
  sign := Or.inl rfl
  positive k hk := Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty
  one := by simp [mean]
  homogeneous k _ r _ := by simp [mean, Finset.mul_sum]
  symmetric k _ e := Equiv.sum_comp e k
  convex := by
    constructor
    · intro k hk l hl a b ha hb hab i
      change 0 < a*k i + b*l i
      rcases ha.eq_or_lt with rfl | ha'
      · simpa [show b = 1 by linarith] using hl i
      exact add_pos_of_pos_of_nonneg (mul_pos ha' (hk i)) (mul_nonneg hb (hl i).le)
    intro k _ l _ a b _ _ _
    simp [mean,Finset.sum_add_distrib,Finset.mul_sum]

theorem increasing (k : Fin n → ℝ) : IncreasingAt mean k := by
  intro i
  have he : (fun z : ℝ => mean (k + z • Pi.single i 1)) = fun z => mean k + z := by
    ext z
    simp [mean,Finset.sum_add_distrib,Pi.single_apply]
  rw [he,((hasDerivAt_id' 0).const_add _).deriv]
  exact one_pos


open scoped Matrix.Norms.Operator

def metric : Forms n →ₗ[ℝ] Mat n where
  toFun W := Matrix.of fun i j => W (false,i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Smooth trace extension with the metric allowed to vary. -/
def speed (W : Forms n) := Matrix.trace ((metric W)⁻¹ * shape W)

theorem speed_smooth {W : Forms n} (hg : metric W = 1) : Smooth speed W := by
  let G := (metric (n := n)).toContinuousLinearMap
  let H := (shape (n := n)).toContinuousLinearMap
  let T := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
  have hw : IsUnit (G W) := by change IsUnit (metric W); rw [hg]; exact isUnit_one
  have ho : ∀ᶠ B in 𝓝 W, IsUnit (G B) :=
    G.continuous.continuousAt.eventually (Units.isOpen.mem_nhds hw)
  have he : speed (n := n) = fun B => T (Ring.inverse (G B) * H B) := by
    ext B
    unfold speed
    rw [Matrix.nonsing_inv_eq_ringInverse]
    rfl
  rw [he]
  filter_upwards [ho] with B hB
  have hi : ContDiffAt ℝ ∞ Ring.inverse (G B) := contDiffAt_ringInverse ℝ hB.unit
  exact T.contDiff.contDiffAt.comp B
    ((hi.comp B G.contDiff.contDiffAt).mul H.contDiff.contDiffAt)

theorem speed_invariant (B : Forms n) (u : Fin n → ℝ) (hu : ∀ i, u i ≠ 0) :
    speed (rescale B u) = speed B := by
  let Q := Matrix.diagonal u
  have hQ : IsUnit Q := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hu i)))
  have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  have hm : metric (rescale B u) = Q * metric B * Q := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change u i * u j * B (false,i,j) = u i * B (false,i,j) * u j
    ring
  have hs : shape (rescale B u) = Q * shape B * Q := by
    ext i j
    simp [Q,shape,rescale,Matrix.mul_diagonal,Matrix.diagonal_mul]
    ring
  rw [speed,speed,hm,hs,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  have hi' := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q⁻¹ Q,hi',one_mul,← Matrix.mul_assoc _ (shape B) Q,
    ← Matrix.mul_assoc _ _ Q,Matrix.trace_mul_comm _ Q,← Matrix.mul_assoc Q Q⁻¹,hi,one_mul]

theorem speed_evaluate {B : Forms n} (hB : metric B = 1)
    (U : Orth n) (d : Fin n → ℝ) (he : rotated (shape B) U = Matrix.diagonal d) :
    speed B = mean d := by
  have hu : star (U : Mat n) * (U : Mat n) = 1 := U.property.1
  rw [speed,hB,inv_one,one_mul,recover he,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,hu,one_mul]
  simp [mean]

theorem formula {W : Forms n} (hg : metric W = 1) : SpectralFormula speed mean W where
  smooth := speed_smooth hg
  invariant := ⟨univ,univ_mem,fun B _ u hu _ => speed_invariant B u hu⟩
  evaluate := Eventually.of_forall fun B hB => speed_evaluate (by
    rw [← hg]
    exact Matrix.ext hB)


/-- The columns of Q are principal directions for the two forms. -/
def Principal (B : Forms n) (k : Fin n → ℝ) : Prop :=
  IsUnit (metric B) ∧ ∃ Q : Mat n, IsUnit Q ∧ shape B * Q = metric B * Q * Matrix.diagonal k

theorem speed_eq_mean {B : Forms n} (hp : Principal B k) : speed B = mean k := by
  obtain ⟨hg,Q,hQ,h⟩ := hp
  have hi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hg)
  have hl := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  have hr := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  have he : (metric B)⁻¹ * shape B = Q * Matrix.diagonal k * Q⁻¹ := by
    calc
      _ = (metric B)⁻¹ * (shape B * Q) * Q⁻¹ := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,hr,Matrix.mul_one]
      _ = _ := by rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rw [speed,he,Matrix.trace_mul_comm,← Matrix.mul_assoc,hl,Matrix.one_mul]
  simp [mean]

section geometry

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The principal frame with speed given on the closed curvature cone.
The frame need not diagonalize the forms smoothly away from the centre. -/
structure Data (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ) where
  X : V → E
  N : V → E
  x : V
  T : V
  v : Fin n → V
  h : Fin n → V → ℝ
  K : V → Fin n → ℝ
  smoothX : Smooth X x
  smoothN : Smooth N x
  smoothH : ∀ i, Smooth (h i) x
  normal : ∀ᶠ z in 𝓝 x, ⟪N z,N z⟫ = 1
  radial : ∀ᶠ z in 𝓝 x, ⟪N z,X z⟫ = 0
  tangent : ∀ i, ⟪D (v i) X x,N x⟫ = 0
  orthogonal : ∀ i j, ⟪D (v i) X x,D (v j) X x⟫ = if i = j then 1 else 0
  sphere : ∀ᶠ z in 𝓝 x, ⟪X z,X z⟫ = 1
  velocity : ∀ᶠ z in 𝓝 x, D T X z = F (K z) • N z
  gauss : ∀ i j, D (v j) (D (v i) X) x =
    if i = j then -X x + k i • N x else 0
  weingarten : ∀ i, D (v i) N x = -k i • D (v i) X x
  rayleigh : ∀ i, ∀ᶠ z in 𝓝 x,
    ⟪N z,D2 (v i) X z⟫ = h i z * ⟪D (v i) X z,D (v i) X z⟫
  principal : ∀ᶠ z in 𝓝 x, Principal (forms X N v z) (K z)
  convex : ∀ᶠ z in 𝓝 x, ∀ i, 0 ≤ K z i

namespace Data
variable (P : Data V E F k)

theorem identity : metric (forms P.X P.N P.v P.x) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact P.orthogonal i j

theorem smooth_forms : Smooth (forms P.X P.N P.v) P.x := by
  have he (i : Bool × Fin n × Fin n) : Smooth (fun z => forms P.X P.N P.v z i) P.x := by
    rcases i with ⟨_|_,i,j⟩
    · exact smooth_inner (P.smoothX.d _) (P.smoothX.d _)
    · exact smooth_inner P.smoothN ((P.smoothX.d _).d _)
  filter_upwards [eventually_all.mpr he] with z hz
  exact contDiffAt_pi.mpr hz

theorem smooth_mean : Smooth (mean ∘ P.K) P.x := by
  have h := P.smooth_forms
  have he : mean ∘ P.K =ᶠ[𝓝 P.x] speed ∘ forms P.X P.N P.v :=
    P.principal.mono fun _ hz => (speed_eq_mean hz).symm
  filter_upwards [h,h.diff.continuousAt.eventually (speed_smooth P.identity),he.eventuallyEq_nhds]
    with z hf hs hz
  exact (hs.comp z hf).congr_of_eventuallyEq hz

variable [NeZero n]

def spectral (H : NormalizedSpeed 1 F) (h0 : F 0 = 0)
    (hc : ContDiffOn ℝ 1 F (cone n)) : SpectralData V E mean k where
  X := P.X
  N := P.N
  x := P.x
  T := P.T
  v := P.v
  f := mean ∘ P.K
  h := P.h
  S := speed
  frame := by
    refine ⟨P.smoothX,P.smoothN,P.smooth_mean,P.smoothH,P.normal,P.radial,P.tangent,
      P.orthogonal,P.sphere,?_,P.gauss,P.weingarten,P.rayleigh⟩
    filter_upwards [P.velocity,P.convex] with z hv hz
    rw [hv,on_cone H h0 hc hz]
    rfl
  formula := formula P.identity
  represent := P.principal.mono fun _ hz => (speed_eq_mean hz).symm

theorem weight_one (H : NormalizedSpeed 1 F) (h0 : F 0 = 0)
    (hc : ContDiffOn ℝ 1 F (cone n)) (i : Fin n) : (P.spectral H h0 hc).a i = 1 := by
  have h := Spectrum.derivative (P.spectral H h0 hc).frame (P.spectral H h0 hc).formula i
  have he : (fun z : ℝ => mean (k + z • Pi.single i 1)) = fun z => mean k + z := by
    ext z
    simp [mean,Finset.sum_add_distrib,Pi.single_apply]
  rw [he] at h
  exact h.unique ((hasDerivAt_id' 0).const_add _)

end Data


variable {Y : Type*} {κ : ℝ → Y → Fin n → ℝ} {r : ℝ → Y → ℝ} {t : ℝ} {y : Y}

/-- Tangent lifts of the normal coordinates and agreement of the
principal curvature tuples and normal curvatures along these lifts. -/
structure Jet (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : (Fin n → ℝ) → ℝ) (κ : ℝ → Y → Fin n → ℝ) (r : ℝ → Y → ℝ) (t : ℝ) (y : Y)
    extends Data V E F (κ t y) where
  j : Fin n
  γ : Fin n → ℝ → Y
  center : ∀ i, γ i 0 = y
  timeH : (fun s => r s y) =ᶠ[𝓝 t] fun s => h j (x + (s-t) • T)
  timeK : (fun s => κ s y) =ᶠ[𝓝 t] fun s => K (x + (s-t) • T)
  spaceH : ∀ i, (fun z => r t (γ i z)) =ᶠ[𝓝 0] fun z => h j (x + z • v i)
  spaceK : ∀ i, (fun z => κ t (γ i z)) =ᶠ[𝓝 0] fun z => K (x + z • v i)

def Jet.toSpectral [NeZero n] (P : Jet V E F κ r t y) (H : NormalizedSpeed 1 F)
    (h0 : F 0 = 0) (hc : ContDiffOn ℝ 1 F (cone n)) : SpectralJet V E mean κ r t y where
  toSpectralData := P.spectral H h0 hc
  j := P.j
  γ := P.γ
  center := P.center
  timeH := P.timeH
  timeF := P.timeK.mono fun _ hz => congrArg mean hz
  spaceH := P.spaceH
  spaceF := fun i => (P.spaceK i).mono fun _ hz => congrArg mean hz

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- A fixed material coordinate system and local principal coordinates. -/
structure Coordinates (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : (Fin n → ℝ) → ℝ) (k : ℝ → B → Fin n → ℝ) (t : ℝ) (z : B)
    extends Data V E F (k t z) where
  β : V → B
  center : β x = z
  regular : Smooth β x
  span : ∀ d : B, d ≠ 0 → ∃ i, ⟪d,D (v i) β x⟫ ≠ 0
  ξ : B → V
  center' : ξ z = x
  regular' : Smooth ξ z
  tuple : k t =ᶠ[𝓝 z] K ∘ ξ
  timeK : (fun s => k s z) =ᶠ[𝓝 t] fun s => K (x + (s-t) • T)
  spaceK : ∀ i, ∀ᶠ u : ℝ in 𝓝 0, K (x + u • v i) = k t (β (x + u • v i))

def Coordinates.toSpectral [NeZero n] {k : ℝ → B → Fin n → ℝ} {z : B}
    (P : Coordinates V E F k t z) (H : NormalizedSpeed 1 F)
    (h0 : F 0 = 0) (hc : ContDiffOn ℝ 1 F (cone n)) :
    SpectralCoordinates V E mean k t z where
  toSpectralData := P.spectral H h0 hc
  β := P.β
  center := P.center
  regular := P.regular
  span := P.span
  smooth := by
    have hm : Smooth (mean ∘ P.K) (P.ξ z) := by rw [P.center']; exact P.smooth_mean
    filter_upwards [P.regular',P.regular'.diff.continuousAt.eventually hm,
      P.tuple.eventuallyEq_nhds] with w hξ hh he
    exact (hh.comp w hξ).congr_of_eventuallyEq (he.mono fun _ hz => congrArg mean hz)
  timeF := P.timeK.mono fun _ hz => congrArg mean hz
  spaceF := fun i => (P.spaceK i).mono fun _ hz => congrArg mean hz

variable [TopologicalSpace Y]

/-- Fixed chart for the scalar operator. The coefficients in this chart
are the inverse metric, its trace and the contracted connection term. -/
structure Chart (V E B : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (F : (Fin n → ℝ) → ℝ) (κ : ℝ → Y → Fin n → ℝ) (y : Y) where
  φ : B → Y
  center : φ 0 = y
  covers : φ '' Metric.ball 0 (1/2) ∈ 𝓝 y
  continuous : ContinuousOn φ (Metric.closedBall 0 1)
  symbol : ℝ × B → B → ℝ
  trace : ℝ × B → ℝ
  drift : ℝ × B → B
  csymbol : ContinuousOn (fun p : (ℝ × B) × B => symbol p.1 p.2)
    ((Iio 0 ×ˢ Metric.closedBall 0 1) ×ˢ Metric.sphere 0 1)
  ctrace : ContinuousOn trace (Iio 0 ×ˢ Metric.closedBall 0 1)
  cdrift : ContinuousOn drift (Iio 0 ×ˢ Metric.closedBall 0 1)
  frames : ∀ τ < 0, ∀ z ∈ Metric.closedBall 0 1,
    ∃ P : Coordinates V E F (fun r => κ r ∘ φ) τ z,
      (fun d => ∑ i, ⟪d,D (P.v i) P.β P.x⟫^2) = symbol (τ,z) ∧
      (∑ i, ‖D (P.v i) P.β P.x‖^2) = trace (τ,z) ∧
      (∑ i, D2 (P.v i) P.β P.x) = drift (τ,z)

def Chart.toSpectral [NeZero n] (A : Chart V E B F κ y) (H : NormalizedSpeed 1 F)
    (h0 : F 0 = 0) (hc : ContDiffOn ℝ 1 F (cone n)) : SpectralChart V E B mean κ y where
  φ := A.φ
  center := A.center
  covers := A.covers
  continuous := A.continuous
  symbol := A.symbol
  trace := A.trace
  drift := A.drift
  csymbol := A.csymbol
  ctrace := A.ctrace
  cdrift := A.cdrift
  frames := by
    intro τ hτ z hz
    obtain ⟨P,hP⟩ := A.frames _ hτ _ hz
    refine ⟨P.toSpectral H h0 hc,?_⟩
    have hw (i) : (P.toSpectral H h0 hc).a i = 1 := P.weight_one H h0 hc i
    simp only [hw,one_mul,one_smul]
    exact hP

end geometry


variable {V E B X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [TopologicalSpace Y] {κ : ℝ → Y → Fin n → ℝ} {y : Y} {t : ℝ}

/-- Temporal regularity of the trace in a material chart follows from
the smooth immersion. -/
theorem Chart.differentiable (A : Chart V E B F κ y) (ht : t < 0) :
    DifferentiableAt ℝ (fun s => mean (κ s y)) t := by
  obtain ⟨P,_⟩ := A.frames _ ht 0 (Metric.mem_closedBall_self (by norm_num))
  have hk : (fun s => κ s y) =ᶠ[𝓝 t] fun s => P.K (P.x + (s-t) • P.T) := by
    simpa [A.center] using P.timeK
  exact ((line_derivative (r := t) P.T P.smooth_mean.diff).congr_of_eventuallyEq
    (hk.mono fun _ hz => congrArg mean hz)).differentiableAt

end AncientSphere.TraceExtension

namespace AncientSphere

open Pinching Variation TraceExtension

variable {V E B X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [Nontrivial B] [TopologicalSpace Y] [ConnectedSpace Y] [CompactSpace Y]
    [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → ℝ} {κ : ℝ → Y → Fin n → ℝ}
    {P N : ℝ → Y → E} {r : ℝ → X → ℝ} {base : X → Y}

/-- Remark 4.3 for a non-equatorial solution with the C¹ assumption of
the journal version. The smooth extension needed for Lemma 2.1 is
constructed above. Strict convexity follows by the strong maximum
principle and (2.1), and Theorem 4.1 then applies to the whole family. -/
theorem remark_4_3_family (hn : 2 ≤ n) (H : NormalizedSpeed 1 F)
    (h0 : F 0 = 0) (hc : ContDiffOn ℝ 1 F (cone n))
    (hk : ∀ t < 0, ∀ y i, 0 ≤ κ t y i)
    (hw : ContinuousOn (fun p : ℝ × Y => κ p.1 p.2) (Iio 0 ×ˢ univ))
    (hchart : ∀ y, Nonempty (Chart V E B F κ y))
    (hp : ∀ t < 0, PrincipalCharts (P t) (N t) (κ t))
    (hb : ∀ t < 0, ClosedBoundary (P t) (N t))
    (hneq : ∃ t < 0, ¬ ∃ e : E, ‖e‖ = 1 ∧ range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0})
    (hbase : Continuous base)
    (hr : ∀ t < 0, ∀ x, 0 ≤ r t x)
    (hr' : ∀ t < 0, ∀ x, r t x ≤ ∑ i, κ t (base x) i)
    (hrc : ContinuousOn (fun p : ℝ × X => r p.1 p.2) (Iio 0 ×ˢ univ))
    (hdir : ∀ t < 0, ∀ y i, ∃ x, base x = y ∧ r t x = κ t y i)
    (he : ∀ t < 0, ∀ x, (∀ z, base z = base x → r t x ≤ r t z) →
      Nonempty (Jet V E F (fun τ => κ τ ∘ base) r t x))
    (hN : ∀ t < 0, ∀ y, DifferentiableAt ℝ (fun s => N s y) t)
    (hv : ∀ t < 0, ∀ y, HasDerivAt (fun s => P s y) (F (κ t y) • N t y) t) :
    (∀ t < 0, ∀ y i, 0 < κ t y i) ∧
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  have hm : Continuous (mean (n := n)) := by unfold mean; fun_prop
  have hm' : ContinuousOn (fun p : ℝ × Y => mean (κ p.1 p.2)) (Iio 0 ×ˢ univ) :=
    hm.comp_continuousOn hw
  obtain ⟨s,hs,hs'⟩ := hneq
  have ha (y) : Nonempty (SpectralChart V E B mean κ y) :=
    ⟨(hchart y).some.toSpectral H h0 hc⟩
  have hj (t : ℝ) (ht : t < 0) (x : X) (hx : ∀ z, base z = base x → r t x ≤ r t z) :
      Nonempty (SpectralJet V E mean (fun τ => κ τ ∘ base) r t x) :=
    ⟨(he t ht x hx).some.toSpectral H h0 hc⟩
  have hpos := Strict.remark_4_3_spectral (P := P) (N := N) hn normalized
    (fun _ _ => hm.continuousAt) (fun k _ => increasing k) hk hm' ha
    ⟨s,hs,hp _ hs,hb _ hs,hs'⟩ hr hdir
    (fun t ht x hx => hj _ ht x fun z _ => hx.le.trans (hr _ ht z))
  refine ⟨hpos,?_⟩
  choose lift hl using fun y => (hdir _ hs y 0).imp fun _ h => h.1
  let k := fun t => κ t ∘ base
  have hK (t) : k t ∘ lift = κ t := by ext y; simp [k,hl]
  have hdir' : ∀ t < 0, ∀ x i, ∃ z, k t z = k t x ∧ r t z = k t x i := by
    intro t ht x i
    obtain ⟨z,hz,hz'⟩ := hdir t ht (base x) i
    exact ⟨z,by simp [k,hz],hz'⟩
  have hF : ContinuousOn (fun p : ℝ × X => mean (k p.1 p.2)) (Iio 0 ×ˢ univ) :=
    hm'.comp ((continuous_fst.prodMk (hbase.comp continuous_snd)).continuousOn)
      fun _ h => ⟨h.1,mem_univ _⟩
  have hF' (t) (ht : t < 0) (x) : 0 < mean (k t x) := normalized.positive _ (hpos _ ht _)
  have he' : ContinuousOn (fun p : ℝ × X => error 1 mean k r p.1 p.2) (Iio 0 ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_const.sub (hrc.div hF fun p h => (hF' _ h.1 _).ne'))
  refine theorem_4_1_family (V := V) (E := E) hn normalized (fun k _ => increasing k)
    (k := k) (fun t ht x => hpos _ ht (base x)) hr hr' hdir' (c := 0)
    le_rfl (by norm_num) he' ?_ lift ?_ hb ?_ hN ?_
  · intro t ht x hmax
    apply hj _ ht x
    intro z hz
    have hh := hmax z
    have heq : k t z = k t x := by simp [k,hz]
    simp only [error,heq,one_mul,sub_le_sub_iff_left] at hh
    exact (div_le_div_iff_of_pos_right (hF' _ ht x)).mp hh
  · intro t ht
    rw [hK]
    exact hp _ ht
  · intro t ht y
    simpa only [k,Function.comp_apply,hl] using (hchart y).some.differentiable ht
  · intro t ht y
    simp only [k,Function.comp_apply,hl,← on_cone H h0 hc (hk _ ht _)]
    exact hv _ ht _

end AncientSphere

