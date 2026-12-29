module

public import AncientSphere.Charts

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Real

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x : E} {L : E ≃ₗᵢ[ℝ] E} {a b t : ℝ}

/-- The latitude sphere of geodesic radius r in the unit sphere. -/
def geodesicSphere (e : E) (r : ℝ) : Set E := {z | ‖z‖ = 1 ∧ ⟪z,e⟫ = cos r}

private theorem cap_section {C : Set E} {B : Set (E × E)}
    (bd : Body C B) (ho : ∀ p ∈ B, ⟪p.1,p.2⟫ = 0) (hc : IsCompact B) (cov : Covers C B) (he : ‖e‖ = 1)
    {c : ℝ} (hcap : ∀ z : E, z ∈ C ↔ c * ‖z - ⟪z,e⟫ • e‖ ≤ ⟪z,e⟫)
    (hx : ‖x‖ = 1) :
    (∃ p ∈ B, p.1 = x) ↔ c * ‖x - ⟪x,e⟫ • e‖ = ⟪x,e⟫ := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ((hcap _).mp (bd.boundary p hp)).eq_or_lt.resolve_right fun hlt => ?_
    have hf : Continuous (fun r : ℝ => p.1 - r • p.2) := by fun_prop
    have hg : IsOpen {z : E | c * ‖z - ⟪z,e⟫ • e‖ < ⟪z,e⟫} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hlim : Tendsto (fun r : ℝ => p.1 - r • p.2) (𝓝[>] 0) (𝓝 p.1) := by
      simpa using (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    obtain ⟨r,hg',hr⟩ := ((hlim.eventually (hg.eventually_mem hlt)).and self_mem_nhdsWithin).exists
    have hmem : p.1-r • p.2 ∈ C := (hcap _).mpr (le_of_lt hg')
    have hj := (bd.supports p hp).2 _ hmem
    rw [inner_sub_left,real_inner_smul_left,inner_self_one (bd.supports _ hp).1] at hj
    linarith [show 0 < r from hr, ho _ hp]
  · intro h_eq
    have hmem := (hcap x).mpr h_eq.le
    apply cov x hmem hx
    by_contra! hbad
    have hi : HasPole B x := by
      intro p hp
      exact lt_of_le_of_ne ((bd.supports _ hp).2 _ hmem) (Ne.symm (hbad _ (bd.supports _ hp)))
    obtain ⟨ε,hε,hm⟩ := pole_margin bd hc hi
    have hx' : x - ε • e ∈ C := by
      apply bd.closedHull
      intro p hp
      rw [inner_sub_left,real_inner_smul_left]
      exact sub_nonneg.mpr (le_trans
        (mul_le_of_le_one_right hε.le (le_one_inner he (bd.supports _ hp).1))
        (hm _ (bd.supports _ hp)))
    have hh := (hcap _).mp hx'
    rw [inner_sub_left,real_inner_smul_left,inner_self_one he,mul_one,
      show x - ε • e - (⟪x,e⟫ - ε) • e = x - ⟪x,e⟫ • e by module] at hh
    linarith

private theorem latitude {c : ℝ} (hc : 0 ≤ c) (hx : ‖x‖ = 1) (he : ‖e‖ = 1) :
    c * ‖x - ⟪x,e⟫ • e‖ = ⟪x,e⟫ ↔ ⟪x,e⟫ = c / √(1+c^2) := by
  have hh : ‖x - ⟪x,e⟫ • e‖^2 = 1 - ⟪x,e⟫^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hx,he,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  have hp : 0 < √(1+c^2) := by positivity
  rw [eq_div_iff hp.ne']
  constructor
  · intro hm
    have hpos : 0 ≤ ⟪x,e⟫ := hm ▸ mul_nonneg hc (norm_nonneg _)
    apply (sq_eq_sq₀ (mul_nonneg hpos hp.le) hc).mp
    have hsq := congrArg (· ^ 2) hm
    rw [mul_pow,hh] at hsq
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith
  · intro hm
    have hpos : 0 ≤ ⟪x,e⟫ := nonneg_of_mul_nonneg_left (hm.symm ▸ hc) hp
    apply (sq_eq_sq₀ (mul_nonneg hc (norm_nonneg _)) hpos).mp
    have hsq := congrArg (· ^ 2) hm
    rw [mul_pow,sq_sqrt (by positivity)] at hsq
    rw [mul_pow,hh]
    linarith

/-- Theorem 1.2 in the unit sphere. The images of all the maps P t are
geodesic spheres with a common pole. Radius π/2 includes the static equator. -/
theorem theorem_1_2 [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X] [Nonempty X]
    (dim : Module.finrank ℝ E = n+2) (hF : Speed F) (solution : Embedded F K M P N k)
    (hH : BoundedPast F k) (reg : Regular F k) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ t ∈ Round.times (diag F),
      ∃ r ∈ Ioc (0:ℝ) (π/2), range (P t) = geodesicSphere e r := by
  have f := solution.charts (by have := NeZero.pos n; omega)
  obtain ⟨e,he,hcap⟩ := f.classify hF dim reg hH
  refine ⟨e,he,?_⟩
  intro t ht
  obtain ⟨c,hc,hmem⟩ := hcap t ht
  have h₀ : 0 ≤ c / √(1+c^2) := by positivity
  have h₁ : c / √(1+c^2) < 1 := by
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact lt_sqrt_of_sq_lt (by linarith)
  have ho : ∀ p ∈ M t, ⟪p.1,p.2⟫ = 0 := by
    rw [f.boundary _ ht]
    rintro _ ⟨z,rfl⟩
    exact f.tangent _ ht z
  refine ⟨arccos (c / √(1+c^2)),⟨arccos_pos.mpr h₁,arccos_le_pi_div_two.mpr h₀⟩,?_⟩
  ext x
  have hi : x ∈ range (P t) ↔ ∃ p ∈ M t, p.1 = x := by
    rw [f.boundary t ht]
    simp
  rw [hi]
  change _ ↔ ‖x‖ = 1 ∧ ⟪x,e⟫ = cos (arccos (c / √(1+c^2)))
  rw [cos_arccos (by linarith) h₁.le]
  by_cases hx : ‖x‖ = 1
  · rw [cap_section (f.body _ ht) ho (f.compact ht) (f.covers _ ht) he hmem hx,
      latitude hc hx he]
    simp [hx]
  · rw [← hi]
    simp only [hx,false_and,iff_false]
    rintro ⟨z,rfl⟩
    exact hx (f.sphere _ ht z)

end AncientSphere

