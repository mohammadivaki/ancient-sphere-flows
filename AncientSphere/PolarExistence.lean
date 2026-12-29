module

public import AncientSphere.StarShaped

/-!
# Existence and uniqueness of the polar graph

The pole lies in the interior of the convex body. On a given meridian
the support inequalities reduce to a lower bound for the cotangent
of the polar angle. Equality with this bound determines the unique
point of the hypersurface on the meridian.
-/

@[expose] public section

noncomputable section

open Set Real
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {M : Set (E × E)} {e x : E}

/-- A meridian about an interior pole meets the boundary exactly once.
The isometry `L` permits coordinates about a reflected pole. -/
theorem polar_exists_unique (bd : Body K M) (hc : IsCompact M)
    (cov : Covers K M) (ho : ∀ p ∈ M, ⟪p.1,p.2⟫ = 0)
    (he : ‖e‖ = 1) (L : E ≃ₗᵢ[ℝ] E) (hi : HasPole M (L e)) (hx : x ∈ equator e) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) π ∧ ∃ q ∈ M, q.1 = L (Graph.arc e x r) := by
  obtain ⟨c,_,hb⟩ := StarAbout.meridian bd hc hi (L x)
  have heq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) π) :
      L (Graph.arc e x r) = sin r • (L x + cot r • L e) := by
    rw [StarAbout.cotangent hr, map_smul, map_add, map_smul]
  obtain ⟨r,hr,hc'⟩ := StarAbout.cot_exists c
  refine ⟨r,⟨hr,?_⟩,?_⟩
  · obtain ⟨hk,p,hp,hz⟩ := (hb _).mpr hc'
    apply cov
    · rw [heq r hr]
      exact bd.scale hk (sin_pos_of_mem_Ioo hr).le
    · rw [L.norm_map, StarAbout.unit_arc he hx]
    · refine ⟨p.2,bd.supports p hp,?_⟩
      rw [heq r hr, real_inner_smul_left, hz, mul_zero]
  · rintro s ⟨hs,p,hp,hp'⟩
    rw [heq s hs] at hp'
    apply cot_strict.injOn hs hr
    rw [hc', ← hb]
    have hs' := sin_pos_of_mem_Ioo hs
    constructor
    · have hk := bd.boundary p hp
      rw [hp'] at hk
      have hh := bd.scale hk (inv_pos.mpr hs').le
      rwa [inv_smul_smul₀ hs'.ne'] at hh
    · refine ⟨p,hp,?_⟩
      have hz := ho p hp
      rw [hp', real_inner_smul_left] at hz
      exact (mul_eq_zero.mp hz).resolve_left hs'.ne'

end AncientSphere
