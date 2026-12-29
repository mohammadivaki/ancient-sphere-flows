module

public import AncientSphere.SmoothFamily
public import AncientSphere.ChartConnected
public import AncientSphere.BundleRemark

/-!
# Strict convexity in Remark 4.3

For the strict convexity assertion alone the dimension may equal one.
If the second fundamental form vanishes, the derivative of the normal
vanishes on each chart. Thus an identically flat slice is an equator.
Apply the strong maximum principle to the speed, then use (2.1) at a
zero minimum of the smallest principal curvature.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere

open Pinching

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ}

/-- Flatness implies constant normal also when the boundary is a curve. -/
theorem Strict.flat_equator [ConnectedSpace Y] {κ : Y → Fin n → ℝ} {X M : Y → E}
    (h : PrincipalCharts X M κ) (hc : ClosedBoundary X M)
    (hk : ∀ y i, κ y i = 0) :
    ∃ e : E, ‖e‖ = 1 ∧ range X = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0} := by
  have hh : IsLocallyConstant M := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro y
    obtain ⟨U,ψ,ho,hconn,hy,hchart⟩ := h.chart y
    have hz (x) (hx : x ∈ U) : fderiv ℝ (M ∘ ψ) x = 0 := by
      obtain ⟨b,hb⟩ := (hchart _ hx).2.2.2.2
      have hh' : (fderiv ℝ (M ∘ ψ) x).toLinearMap = 0 := by
        apply b.ext
        intro i
        have hbi := hb i
        rw [hk,neg_zero,zero_smul] at hbi
        exact hbi
      exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hh' v
    obtain ⟨x,hx,rfl⟩ := mem_of_mem_nhds hy
    filter_upwards [hy] with z hz'
    obtain ⟨u,hu,rfl⟩ := hz'
    exact ho.is_const_of_fderiv_eq_zero hconn (f := M ∘ ψ)
      (fun q hq => ((hchart q hq).2.1.differentiableAt (by simp)).differentiableWithinAt)
      hz hu hx
  obtain ⟨y⟩ := ‹ConnectedSpace Y›.toNonempty
  have he (z) := hh.apply_eq_of_preconnectedSpace z y
  refine ⟨M y,hc.unit_normal _,?_⟩
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨hc.unit _,by rw [← he u]; exact hc.orthogonal _⟩
  rintro ⟨hz,hz'⟩
  exact hc.covers _ hz (fun u => by rw [he u]; exact hz'.ge) ⟨y,hz'⟩

variable [FiniteDimensional ℝ E] [NeZero n] [CompactSpace Y]

namespace Bundle

open TraceExtension

/-- On the closed cone the normalized speed agrees with the trace by
homogeneity and differentiability at zero. -/
theorem Family.strict_normalized [ConnectedSpace Y] (f : Family F K P N k)
    (hF : Speed F) (H : NormalizedSpeed 1 F)
    (hc : ContDiffOn ℝ 1 F (Ici 0))
    (hneq : ∃ t < 0, ¬ ∃ e : E, ‖e‖ = 1 ∧ range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}) :
    ∀ t < 0, ∀ y i, 0 < k t y i := by
  have hJ := (lemma_3_1_ii hF H.homogeneous).1
  have hg (s : ℝ) (hs : s < 0) : s ∈ Round.times (diag F) := by rwa [hJ]
  have hk (s : ℝ) (hs : s < 0) (y : Y) (j : Fin n) : 0 ≤ k s y j :=
    f.convex _ (hg s hs) y j
  have hm : Continuous (mean (n := n)) := by unfold mean; fun_prop
  have hw : ContinuousOn (fun p : ℝ × Y => mean (k p.1 p.2)) (Iio 0 ×ˢ univ) :=
    hm.comp_continuousOn (hJ ▸ f.kc)
  have hcharts (y) : Nonempty (Strict.Chart (V n) E (D n) mean k y) :=
    ⟨((f.chart hJ y).some.toSpectral H hF.zero hc).toChart (fun _ _ _ => increasing _)⟩
  obtain ⟨A⟩ := Strict.scalar_equation normalized (fun _ _ => hm.continuousAt) hk hw hcharts
  have hpos : ∃ s < 0, ∃ y, 0 < mean (k s y) := by
    obtain ⟨s,hs,hneq⟩ := hneq
    by_contra! h
    apply hneq
    apply Strict.flat_equator (f.principalCharts hJ hs) (f.boundary hJ hs)
    intro y i
    have hu := Finset.single_le_sum (f := k s y)
      (fun j _ => hk _ hs y j) (Finset.mem_univ i)
    exact le_antisymm (hu.trans (h s hs y)) (hk _ hs y i)
  obtain ⟨m,⟨C⟩⟩ := finite_cover f
  have hr (t) (ht : t < 0) (x) : 0 ≤ C.normal t x := (C.bounds f hJ ht x).1
  intro t ht y i
  have hf := A.positive hpos ht y
  refine (hk t ht y i).lt_of_ne fun hz => ?_
  obtain ⟨x,rfl,hx⟩ := C.principal f hJ ht y i
  have h0 := hx.trans hz.symm
  obtain ⟨R,_⟩ := C.jet f hJ ht x one_ne_zero (fun b _ => by simpa [h0] using hr _ ht b)
  exact (R.toSpectral H hF.zero hc).at_zero normalized (fun _ _ => hm.continuousAt)
    ht (hk _ ht _) (increasing _) hr hf h0

end Bundle

open TimeChange

/-- Remark 4.3. Every non-equatorial, convex ancient solution under the
speed hypotheses of the remark is strictly convex, in any positive dimension. -/
theorem remark_4_3_strict [Nonempty Y] (hF : Assumption_1_1 F)
    (hhom : ∀ d, (∀ i, 0 < d i) → ∀ r : ℝ, 0 < r → F (r • d) = r * F d)
    (hconv : ConvexOn ℝ {d | ∀ i, 0 < d i} F)
    (hc : ContDiffOn ℝ 1 F (Ici 0))
    (f : SmoothConvex F K P N) (hm : f.moves)
    (hneq : ∃ t < 0, ¬ ∃ e : E, ‖e‖ = 1 ∧ range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}) :
    ∀ t < 0, ∀ y i, 0 < f.κ t y i := by
  have hJ := (lemma_3_1_ii hF.speed hhom).1
  let g := f.family hm hJ
  let : ConnectedSpace Y := ClassicalSolution.connected f.dimension g.toClassicalSolution hJ
  obtain ⟨a,ha,H⟩ := normalized hF.speed (Or.inl rfl) hhom (by simpa using hconv)
  have hG := Bundle.scaled_speed hF.speed ha
  have hJ' := (lemma_3_1_ii hG H.homogeneous).1
  have neg (s : ℝ) (hs : s < 0) : s/a < 0 := div_neg_of_neg_of_pos hs ha
  obtain ⟨u,hu,hu'⟩ := hneq
  have hpos := (g.scaled ha hJ hJ').strict_normalized hG H (contDiffOn_const.mul hc)
    ⟨u/a,neg u hu,by simpa only [atTime,mul_div_cancel₀ _ ha.ne'] using hu'⟩
  intro s hs
  simpa only [atTime,mul_div_cancel₀ _ ha.ne'] using hpos _ (neg s hs)

end AncientSphere
