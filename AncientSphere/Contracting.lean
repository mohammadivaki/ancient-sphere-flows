module

public import AncientSphere.Evolution
public import AncientSphere.LatitudeAxis

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Pinching Variation Real
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
variable {P N : ℝ → Y → E} {r : ℝ → ℝ}

/-- The final geometric implication of Theorem 4.1. The time derivative of
the latitude is positive and the center is independent of time. -/
theorem contracting_spheres
    (hclosed : ∀ t < 0, ClosedBoundary (P t) (N t))
    (hr : ∀ t < 0, 0 < r t) (hrd : ∀ t < 0, DifferentiableAt ℝ r t)
    (hN : ∀ t < 0, ∀ y, DifferentiableAt ℝ (fun s => N s y) t)
    (ha : ∀ t < 0, ∀ y z, N t y + r t • P t y = N t z + r t • P t z)
    {f : ℝ → ℝ} (hf : ∀ t < 0, 0 < f t)
    (hv : ∀ t < 0, ∀ y, HasDerivAt (fun s => P s y) (f t • N t y) t) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c : ℝ → ℝ, StrictMonoOn c (Iio 0) ∧
      ∀ t < 0, c t ∈ Ioo (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c t} := by
  obtain ⟨y₀⟩ := ‹ConnectedSpace Y›.toNonempty
  let A := fun t => N t y₀ + r t • P t y₀
  let e := fun t => ‖A t‖⁻¹ • A t
  let c := fun t => r t / ‖A t‖
  have sph (t : ℝ) (ht : t < 0) :
      ‖e t‖ = 1 ∧ c t ∈ Ico (0:ℝ) 1 ∧
        range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e t⟫ = c t} :=
    (hclosed t ht).spherical_center (hr t ht).le (fun y => ha t ht y y₀)
  have hn (t : ℝ) (ht : t < 0) (y : Y) : ⟪N t y,A t⟫ = 1 := by
    unfold A
    rw [← ha t ht y y₀,inner_add_right,real_inner_smul_right,real_inner_comm (P t y),
      (hclosed t ht).orthogonal,real_inner_self_eq_norm_sq,(hclosed t ht).unit_normal]
    ring
  have hpos (t : ℝ) (ht : t < 0) : 0 < ‖A t‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have := hn t ht y₀
    simp [hz] at this
  have hd (t : ℝ) (ht : t < 0) : HasDerivAt e 0 t ∧ HasDerivAt c (f t / ‖A t‖) t := by
    have hA : DifferentiableAt ℝ A t :=
      (hN t ht y₀).add ((hrd t ht).smul (hv t ht y₀).differentiableAt)
    have hnA := hA.norm ℝ (norm_pos_iff.mp (hpos _ ht))
    have he : DifferentiableAt ℝ e t := (hnA.inv (hpos _ ht).ne').smul hA
    have hc : DifferentiableAt ℝ c t := (hrd _ ht).div hnA (hpos _ ht).ne'
    have h0 : HasDerivAt (fun s => ⟪e s,e s⟫) 0 t := by
      apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds ht] with s hs
      rw [real_inner_self_eq_norm_sq,(sph s hs).1,one_pow]
    have heq := (he.hasDerivAt.inner ℝ he.hasDerivAt).unique h0
    rw [real_inner_comm (deriv e t)] at heq
    have hperp : ⟪deriv e t,e t⟫ = 0 := by linarith
    have hdiff (y : Y) : f t / ‖A t‖ + ⟪P t y,deriv e t⟫ = deriv c t := by
      have hh : HasDerivAt (fun s => ⟪P s y,e s⟫) (deriv c t) t := by
        apply hc.hasDerivAt.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds ht] with s hs
        exact (show P s y ∈ {z : E | ‖z‖ = 1 ∧ ⟪z,e s⟫ = c s} by
          rw [← (sph s hs).2.2]; exact ⟨_,rfl⟩).2
      have h := ((hv t ht y).inner ℝ he.hasDerivAt).unique hh
      rw [real_inner_smul_left,show e t = ‖A t‖⁻¹ • A t from rfl,real_inner_smul_right,
        hn _ ht,mul_one,← div_eq_mul_inv] at h
      exact (add_comm _ _).trans h
    obtain ⟨he₀,hc₀,hrange⟩ := sph t ht
    have hz : deriv e t = 0 := by
      have he' := latitude_axis (w := deriv e t) (d := deriv c t - f t / ‖A t‖)
        he₀ hc₀ (by
          intro z hn hz
          obtain ⟨y,rfl⟩ := (show z ∈ range (P t) by rw [hrange]; exact ⟨hn,hz⟩)
          linarith only [hdiff y])
      rwa [hperp,zero_smul] at he'
    have hcd := hdiff y₀
    rw [hz,inner_zero_right,add_zero] at hcd
    exact ⟨hz ▸ he.hasDerivAt,hcd.symm ▸ hc.hasDerivAt⟩
  have hemi (t : ℝ) (ht : t < 0) : e t = e (-1) :=
    isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio _).isPreconnected
      (fun z hz => (hd z hz).1.differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).1.deriv) ht (show (-1 : ℝ) < 0 by norm_num)
  refine ⟨_,(sph (-1) (by norm_num)).1,c,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Iio _)
      (fun z hz => (hd z hz).2.continuousAt.continuousWithinAt)
    intro z hz
    have hz' : z < 0 := interior_subset hz
    rw [(hd z hz').2.deriv]
    exact div_pos (hf _ hz') (hpos _ hz')
  · intro t ht
    rw [← hemi _ ht]
    exact ⟨⟨div_pos (hr _ ht) (hpos _ ht),(sph _ ht).2.1.2⟩,(sph _ ht).2.2⟩

