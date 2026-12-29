import AncientSphere.HarnackImmersion
import AncientSphere.SmoothConvex

/-!
# From Proposition 3.4 to Theorem 1.2

The principal curvatures in the Harnack estimate are exactly the ordered
eigenvalues of the material immersion. The upper limit required in Theorem
1.2 is a consequence of Proposition 3.4 in the homogeneous convex case.
-/

open TauCeti HarnackFlows Function Set Real
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace AncientSphere.Harnack.StrictImmersion

open AncientSphere.Bundle

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (D n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,D n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : StrictImmersion (n := n) M V) {F : PrincipalSpeed n} {K : ℝ → Set V}

omit [T2Space M] in
theorem convexSolution (h : S.Evolves F) (hs : Speed F.Φ)
    (hc : ∀ t < 0, ConvexSlice (K t) (S.P t) (S.N t))
    (hi : ∀ t < 0, Injective (S.P t)) :
    ConvexSolution F.Φ K S.P S.N S.k := by
  have ht := (lemma_3_1_ii hs F.hom).1
  obtain ⟨hp,hn,hN⟩ := material_continuity isOpen_Iio S.charts
  have hd := definedAt_of_charts S.dimension isOpen_Iio S.charts
    (fun t h i => ((hc t h).point i).2) (fun t h => (hc t h).unit)
    (fun t h => (hc t h).tangent) hi
  constructor <;> rw [ht]
  · exact hp
  · exact hn
  · exact hN
  · exact hc
  · exact hi
  · exact hd
  · exact S.ordered
  · exact S.continuous_k
  · exact S.coordinates
  · exact S.velocity_iff.mp h

variable [Nonempty M]

theorem pastLimsup_lt_top (h : S.Evolves F) (hs : Speed F.Φ)
    (hF : ConvexOn ℝ (posCone n) F.Φ) : pastLimsup F.Φ S.k < ⊤ :=
  (boundedPast_iff_limsup hs).mp (S.boundedPast h hs hF)

/-- Applying Proposition 3.4 to the given ancient solution eliminates the
backward bound from the hypotheses in the strictly convex homogeneous case. -/
theorem classify (h : S.Evolves F) (hs : Speed F.Φ)
    (hF : ConvexOn ℝ (posCone n) F.Φ)
    (hc : ∀ t < 0, ConvexSlice (K t) (S.P t) (S.N t))
    (hi : ∀ t < 0, Injective (S.P t)) :
    ∃ e : V, ‖e‖ = 1 ∧ ∀ t < 0,
      ∃ r ∈ Ioc (0:ℝ) (π/2), range (S.P t) = geodesicSphere e r := by
  have ht := (lemma_3_1_ii hs F.hom).1
  have hg := theorem_1_2_convex S.dimension hs (S.convexSolution h hs hc hi)
    (S.pastLimsup_lt_top h hs hF) (Or.inl (by rw [ht]; exact S.positive))
  rw [ht] at hg
  exact hg

end AncientSphere.Harnack.StrictImmersion

namespace AncientSphere.Assumption_1_1

variable {n : ℕ} {f : (Fin n → ℝ) → ℝ}

/-- If strict monotonicity in Proposition 3.4 is read in the order sense,
convexity gives strict positivity of each derivative. -/
theorem partial_pos (h : Assumption_1_1 f) (hm : StrictMonoOn f (posCone n))
    (hf : ConvexOn ℝ (posCone n) f) (k : Fin n → ℝ) (hk : k ∈ posCone n) (i : Fin n) :
    0 < fderiv ℝ f k (Pi.single i 1) := by
  let v : Fin n → ℝ := Pi.single i 1
  let L : ℝ →ᵃ[ℝ] (Fin n → ℝ) := AffineMap.lineMap k (v + k)
  let a := -(k i)/2
  have ha : a < 0 := by unfold a; linarith [hk i]
  have hL (s : ℝ) : L s = s • v + k := by
    rw [show L = _ from rfl, AffineMap.lineMap_apply_module',add_sub_cancel_right]
  have h0 : L 0 = k := by rw [hL,zero_smul,zero_add]
  have hi : L a i = a + k i := by simp [hL,v]
  have hj (j : Fin n) (hne : j ≠ i) : L a j = k j := by simp [hL,v,hne]
  have hka : L a ∈ posCone n := by
    intro j
    by_cases hji : j = i
    · rw [hji,hi]; unfold a; linarith [hk i]
    · rw [hj j hji]; exact hk j
  have hlt : L a < k := by
    apply lt_of_le_not_ge
    · intro j
      by_cases hji : j = i
      · rw [hji,hi]; linarith
      · exact (hj j hji).le
    · intro he; linarith [he i]
  have hd : HasDerivAt L v 0 := by
    rw [show ⇑L = _ from funext hL]
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).add_const k
  have hs := (h.smooth.contDiffAt ((isOpen_posCone n).mem_nhds hk)).differentiableAt (by simp)
  have he := hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm
  rw [← he.deriv]
  refine lt_of_lt_of_le ?_ ((hf.comp_affineMap L).slope_le_deriv hka
    (show L 0 ∈ posCone n by rwa [h0]) ha he.differentiableAt)
  rw [slope_def_field,comp_apply,comp_apply,h0]
  exact div_pos (sub_pos.mpr (hm hka hk hlt)) (sub_pos.mpr ha)

end AncientSphere.Assumption_1_1

namespace AncientSphere.Harnack.StrictImmersion

open AncientSphere.Bundle

/-- Assumption 1.1 and the strict monotonicity, homogeneity and convexity
in Proposition 3.4. The equation uses the material derivative of the position. -/
theorem classify_of_strictMono {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (D n) M] [T2Space M] [IsManifold 𝓘(ℝ,D n) ∞ M] [CompactSpace M] [Nonempty M]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : StrictImmersion (n := n) M V) {f : (Fin n → ℝ) → ℝ} {K : ℝ → Set V}
    (hs : Assumption_1_1 f) (hm : StrictMonoOn f (posCone n))
    (hh : ∀ k ∈ posCone n, ∀ r : ℝ, 0 < r → f (r • k) = r * f k)
    (hf : ConvexOn ℝ (posCone n) f)
    (motion : ∀ t < 0, ∀ y : M, HasDerivAt (fun s => S.P s y) (f (S.k t y) • S.N t y) t)
    (hc : ∀ t < 0, ConvexSlice (K t) (S.P t) (S.N t))
    (hi : ∀ t < 0, Injective (S.P t)) :
    ∃ e : V, ‖e‖ = 1 ∧ ∀ t < 0,
      ∃ r ∈ Ioc (0:ℝ) (π/2), range (S.P t) = geodesicSphere e r :=
  S.classify (F := hs.principal (hs.partial_pos hm hf) hh) (S.velocity_iff.mpr motion)
    hs.speed hf hc hi

end AncientSphere.Harnack.StrictImmersion
