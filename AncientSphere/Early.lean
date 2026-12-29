module

public import AncientSphere.Atlas
public import AncientSphere.Convergence
public import AncientSphere.Initial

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

variable [FiniteDimensional ℝ E] {t₀ : ℝ}

/-- Integrating the C¹ estimate along a shortest great-circle arc. -/
theorem arc_lipschitz (hd : 3 ≤ Module.finrank ℝ E)
    {u : E → ℝ} {α : ℝ} (ha : 0 ≤ α)
    (hu : ∀ x ∈ equator e, ∀ v, direction e x v → DifferentiableAt ℝ (along u x v) 0)
    (hg : ∀ x ∈ equator e, ∀ v, direction e x v → |grad u x v| ≤ α/2)
    (x : E) (hx : x ∈ equator e) (y : E) (hy : y ∈ equator e) :
    |u x - u y| ≤ α * (2 * arcsin (‖x-y‖/2)) := by
  obtain ⟨a,ha₀,haxy,v,hv,heq⟩ := arc_between hy hx (exists_direction hd e y)
  have hd' (s : ℝ) : HasDerivAt (along u y v) (grad u (arc y v s) (meridian y v s)) s := by
    have hh := hu _ (arc_mem hy hv s) _ (meridian_dir hy hv s)
    have he : along u (arc y v s) (meridian y v s) = fun t => along u y v (t+s) := by
      ext t; simp [along,arc_shift]
    rw [grad,he]
    rw [he] at hh
    exact shifted_curve hh
  have hh : |along u y v a - along u y v 0| ≤ α / 2 * a := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := a) (f := along u y v)
        (C := α/2) (fun s _ => (hd' s).hasDerivWithinAt)
        (fun s _ => by rw [Real.norm_eq_abs]; exact hg _ (arc_mem hy hv s) _ (meridian_dir hy hv s))
        a ⟨ha₀,le_rfl⟩
  simp only [along,arc_zero,← heq] at hh
  have hl : ‖x-y‖ / 2 ≤ 1 := by linarith [norm_sub_le x y,hx.1,hy.1]
  have har := sin_le (arcsin_nonneg.mpr (by positivity : 0 ≤ ‖x-y‖/2))
  rw [sin_arcsin (by linarith [norm_nonneg (x-y)]) hl] at har
  nlinarith

/-- Identification of the limiting height after Theorem 5.4. -/
theorem limit_radius (h : Nested J K M) (he : e ∈ poles J K)
    (hlim : limitCone J K = {x : E | 0 ≤ ⟪x,e⟫}) (ht : t₀ ∈ J)
    (hi : ∀ m ∈ polar (K t₀), 0 < ⟪e,m⟫)
    {r : ℝ → E → ℝ} (hr : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, r t x ∈ Ioo (0:ℝ) π)
    (hrep : ∀ t ∈ J, t ≤ t₀ → ∀ x ∈ equator e, ∀ z : ℝ, x + z • e ∈ K t ↔ cot (r t x) ≤ z)
    (x : E) (hx : x ∈ equator e) :
    (⨆ t : {t : ℝ // t ∈ J ∧ t ≤ t₀}, r t.val x) = π/2 := by
  let I := {t : ℝ // t ∈ J ∧ t ≤ t₀}
  let : Nonempty I := ⟨⟨t₀,ht,le_rfl⟩⟩
  have hr' (s : I) := hr _ s.property.1 s.property.2 x hx
  have hπ : π/2 ∈ Ioo (0:ℝ) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hup (s : I) : r s.val x ≤ π/2 := by
    have hm := (he _ s.property.1).2 _
      ((hrep _ s.property.1 s.property.2 x hx _).mpr le_rfl)
    rw [inner_add_left,hx.2,real_inner_smul_left,inner_self_one (he _ ht).1] at hm
    rw [← cot_order hπ (hr' s),cot_eq_cos_div_sin (π/2),cos_pi_div_two,zero_div]
    linarith
  have hbd : BddAbove (range fun s : I => r s.val x) := ⟨π/2, by rintro _ ⟨s,rfl⟩; exact hup s⟩
  apply le_antisymm (ciSup_le hup)
  by_contra! hlt
  obtain ⟨b,hb,hbπ⟩ := exists_between hlt
  let s₀ : I := ⟨t₀,ht,le_rfl⟩
  have hpos := (hr' s₀).1.trans_le (le_ciSup hbd s₀)
  have hc := Round.cot_pos (r := b) ⟨hpos.trans hb,hbπ⟩
  have hm : x ∈ limitCone J K := by rw [hlim]; exact hx.2.ge
  obtain ⟨s,hs,hle,hs'⟩ := h.past_approx ht hi (fun _ hp => hp.2 x hm) hc
  have hk := (cot_order (hr s hs hle x hx) ⟨hpos.trans hb,hbπ.trans hπ.2⟩).mp
    ((hrep s hs hle x hx _).mp hs')
  exact hb.not_ge (hk.trans (le_ciSup hbd (⟨s,hs,hle⟩ : I)))

end AncientSphere
