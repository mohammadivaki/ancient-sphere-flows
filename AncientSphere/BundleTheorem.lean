import AncientSphere.BundlePrincipal
import AncientSphere.SpectralExtension

/-!
# Theorem 4.1 in material coordinates
-/

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}
    [FiniteDimensional ℝ E] [NeZero n] {A : Patch P N y n}


open Pinching
open Variation (Smooth SpectralJet IncreasingAt)

namespace Cover

variable {m : ℕ} (C : Cover P N n m)

theorem extremum (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0)
    (hF : Speed F) (hk : ∀ s < 0, ∀ b i, 0 < k s b i) (ht : t < 0)
    (x : Dir n m) {σ : ℝ} (hs : σ ≠ 0)
    (hm : ∀ b, C.base b = C.base x → σ * C.normal t x ≤ σ * C.normal t b) :
    Nonempty (SpectralJet (V n) E F (fun s => k s ∘ C.base) C.normal t x) := by
  obtain ⟨R,hr,hr'⟩ := C.jet f hJ ht x hs hm
  let G := Variation.forms R.X R.N R.v
  have B : Variation.Frame R.X R.N R.x R.T R.v (F ∘ R.K) (k t (C.base x)) R.h :=
    ⟨R.smoothX,R.smoothN,hr,R.smoothH,R.normal,R.radial,R.tangent,R.orthogonal,
      R.sphere,R.velocity,R.gauss,R.weingarten,R.rayleigh⟩
  obtain ⟨L,_,hL,he⟩ := spectral_extension hF (hk t ht (C.base x)) R.identity
    (Variation.Spectrum.principal_shape B)
  have heq : F ∘ R.K =ᶠ[𝓝 R.x] L ∘ G := by
    filter_upwards [R.smooth_forms.diff.continuousAt.eventually he,hr',R.principal] with u hu hk' hp
    obtain ⟨s,hs',b,hb⟩ := hk'
    exact (hu (R.K u) (by rw [hb]; exact hk s hs' b) hp).symm
  exact ⟨{
    X := R.X
    N := R.N
    x := R.x
    T := R.T
    v := R.v
    f := F ∘ R.K
    h := R.h
    S := L
    frame := B
    formula := hL
    represent := heq
    j := R.j
    γ := R.γ
    center := R.center
    timeH := R.timeH
    timeF := R.timeK.mono fun _ hz => congrArg F hz
    spaceH := R.spaceH
    spaceF := fun i => (R.spaceK i).mono fun _ hz => congrArg F hz }⟩

end Cover

variable [CompactSpace Y] [ConnectedSpace Y]

/-- Theorem 4.1. The hypotheses on the solution consist of the equations
of motion, smooth embedded coordinates and strict convexity. -/
theorem Family.theorem_4_1 (f : Family F K P N k) (hn : 2 ≤ n) {σ : ℝ}
    (hF : Speed F) (hsign : σ = 1 ∨ σ = -1)
    (hhom : ∀ d, (∀ i, 0 < d i) → ∀ r : ℝ, 0 < r → F (r • d) = r * F d)
    (hconv : ConvexOn ℝ {d | ∀ i, 0 < d i} (fun d => σ * F d))
    (hm : ∀ d, (∀ i, 0 < d i) → IncreasingAt F d)
    (hk : ∀ t < 0, ∀ y i, 0 < k t y i)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : σ = -1 → ∀ t < 0, ∀ y, ∑ i, k t y i ≤ c * F (k t y)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  have hJ := (lemma_3_1_ii hF hhom).1
  obtain ⟨m,⟨C⟩⟩ := finite_cover f
  let d := fun s => k s ∘ C.base
  have hp (s) (hs : s < 0) (x) : 0 < F (d s x) := hF.pos _ (hk _ hs _)
  have hkc : ContinuousOn (Function.uncurry k) (Iio 0 ×ˢ univ) := hJ ▸ f.kc
  have hdc : ContinuousOn (fun p : ℝ × Dir n m => d p.1 p.2) (Iio 0 ×ˢ univ) :=
    hkc.comp ((continuous_fst.prodMk (C.base_continuous.comp continuous_snd)).continuousOn)
      fun _ h => ⟨h.1,mem_univ _⟩
  have hfc := hF.cont.comp hdc (fun p h i => (hk _ h.1 (C.base p.2) i).le)
  have he : ContinuousOn (fun p : ℝ × Dir n m => error σ F d C.normal p.1 p.2)
      (Iio 0 ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_const.sub ((C.normal_continuous f hJ).div hfc
      fun _ h => (hp _ h.1 _).ne'))
  have hs : σ ≠ 0 := by rcases hsign with rfl|rfl <;> norm_num
  have hd : ∀ s < 0, ∀ x i, ∃ b, d s b = d s x ∧ C.normal s b = d s x i := by
    intro s h x i
    obtain ⟨b,hb,hb'⟩ := C.principal f hJ h (C.base x) i
    exact ⟨b,congrArg (k s) hb,hb'⟩
  choose L hL using fun y => (C.principal f hJ (by norm_num : (-1:ℝ) < 0) y 0).imp
    fun _ h => h.1
  have hL' (s) : d s ∘ L = k s := by ext b; simp [d,hL]
  have hneg (s) (ht : s < 0) : s ∈ Round.times (diag F) := by rwa [hJ]
  refine theorem_4_1_original_time (V := V n) (E := E) (P := P) (N := N)
    (k := d) (h := C.normal) hn hF hsign hhom hconv hm
    (fun s h x => hk s h (C.base x)) (fun s h x => (C.bounds f hJ h x).1)
    (fun s h x => (C.bounds f hJ h x).2) hd hc (fun e s h x => hb e s h (C.base x))
    he ?_ L ?_ (fun _ h => f.boundary hJ h) ?_ (fun _ h => f.normal_time _ (hneg _ h)) ?_
  · intro s h x hmax
    apply C.extremum f hJ hF hk h x hs
    intro b hb'
    have hdb : d s b = d s x := congrArg (k s) hb'
    specialize hmax b
    simpa only [error,hdb,mul_sub,sub_le_sub_iff_left,← mul_div_assoc,
      div_le_div_iff_of_pos_right (hp s h x)] using hmax
  · intro s h
    rw [hL']
    exact f.principalCharts hJ h
  · intro s h y
    simpa only [d,Function.comp_apply,hL] using f.speed_derivative hJ h y
  · intro s h y
    simpa only [d,Function.comp_apply,hL] using f.motion s (hneg _ h) y

end AncientSphere.Bundle
