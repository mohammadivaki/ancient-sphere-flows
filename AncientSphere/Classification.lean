module

public import AncientSphere.ReflectionC1

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open AncientSphere.Graph Real

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x : E} {L : E ≃ₗᵢ[ℝ] E} {a b t : ℝ}

namespace Flow

variable [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X] [Nonempty X]
  (f : Flow F K M P N k) (hF : Speed F) (dim : Module.finrank ℝ E = n+2)
  (reg : Regular F k)

include f hF dim reg

/-- Theorem 1.2. The pole of the geodesic spheres is fixed throughout the flow. -/
theorem classify (hH : BoundedPast F k) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ t ∈ Round.times (diag F), IsCap (K t) e := by
  obtain ⟨e,he,hlim,hu⟩ := f.backward hF dim hH
  obtain ⟨u,hC⟩ := f.backward_c1 hF dim hH he hlim hu
  obtain ⟨t₀,ht₀,_⟩ := hH
  have hn := (he _ ht₀).1
  obtain ⟨T,hT,hpres⟩ := f.lemma_6_5 hF dim reg hn hC
  have h := f.nested hF dim ⟨T,hT⟩
  have hd : 3 ≤ Module.finrank ℝ E := by have := NeZero.pos n; omega
  have hdir := exists_equator hd e
  have hround (s : ℝ) (hs : s ∈ Round.times (diag F)) (hin : HasPole (M s) e) :
      IsCap (K s) e := by
    refine reflection_symmetry (h.body _ hs) hn (he s hs) hin hdir ?_ (f.compact hs)
    intro v _ hv
    have hev : ⟪e,v⟫ = 0 := by rw [real_inner_comm,hv]
    by_cases hst : s ≤ T
    · have hcont : Continuous (fun V : E => -⟪e,V⟫) := by fun_prop
      have hsmall : -⟪e,v⟫ < sin (π/8) := by
        rw [hev,neg_zero]
        exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
      filter_upwards [(hcont.tendsto v).eventually (gt_mem_nhds hsmall)] with V hV hv' ht'
      exact hpres s hs hst V hv' ht' (le_of_lt hV)
    · obtain ⟨ε,hε,hmin⟩ := pole_margin (h.body _ hs) (f.compact hs) hin
      have hcont : Continuous (fun V : E => ‖e - mirror V e‖) := by unfold mirror; fun_prop
      have hsmall : ‖e - mirror v e‖ < ε := by simpa [mirror,hev] using hε
      filter_upwards [(hcont.tendsto v).eventually (gt_mem_nhds hsmall)] with V hdist hv' ht'
      obtain ⟨d,hd,hcot⟩ := StarAbout.cot_exists (max (cot (π/4)) ε⁻¹)
      have hd' : d ≤ π/4 :=
        (cot_order ⟨by positivity,by linarith [pi_pos]⟩ hd).mp (by rw [hcot]; exact le_max_left _ _)
      have hcap (x : E) (hx : x ∈ equator e) : arc e x d ∈ K s := by
        rw [StarAbout.cotangent hd]
        apply (h.body _ hs).scale _ (sin_pos_of_mem_Ioo hd).le
        apply (h.body _ hs).closedHull
        intro p hp
        have hm := (h.body _ hs).supports p hp
        have hh := abs_real_inner_le_norm x p.2
        rw [hx.1,hm.1,mul_one] at hh
        have hc : ε⁻¹ ≤ cot d := by rw [hcot]; exact le_max_right _ _
        have hh' := mul_le_mul hc (hmin _ hm) hε.le ((inv_pos.mpr hε).le.trans hc)
        rw [inv_mul_cancel₀ hε.ne'] at hh'
        rw [inner_add_left,real_inner_smul_left]
        linarith [(abs_le.mp hh).1]
      apply f.propagate_c1 hF dim reg h hn hC hs (fun _ hm => hε.trans_le (hmin _ hm)) hv' ht'
        hd.1 hd' hcap
      intro m hm
      have hh := (le_abs_self _).trans (abs_real_inner_le_norm (e - mirror V e) m)
      rw [inner_sub_left,hm.1,mul_one] at hh
      change ‖e - mirror V e‖ < ε at hdist
      linarith [hmin m hm]
  obtain ⟨s,hs,hstart⟩ := h.eventually_in hu (U := {m | 0 < ⟪e,m⟫})
    (isOpen_lt continuous_const (by fun_prop)) (by simp [hn])
  have hi : HasPole (M s) e := fun _ hp => hstart _ hs le_rfl ((h.body _ hs).supports _ hp)
  exact ⟨e,hn,fun t ht =>
    (h.continue_caps (convex_times _) hn hs hi f.normal f.boundary hround t ht).2⟩

end Flow
end AncientSphere

