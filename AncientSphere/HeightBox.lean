module

public import AncientSphere.HeightSpectrum

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 
namespace Graph
open Real
open scoped NNReal
variable {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → ℝ}
variable {a b t d B y z : ℝ} {e x : E} {u w : Solution F e a b}

variable [FiniteDimensional ℝ E]

/-- A common box for all the eigenvalues on the height intervals of
(6.3). The box is contained in the open cone in the strictly convex case. -/
theorem height_box (h : Speed F) (u : Solution F e a b)
    (hne : (Icc a b ×ˢ equator e).Nonempty) (hB : 0 < B) :
    ∃ (L : ℝ≥0) (K : ℝ), 0 ≤ K ∧
      ∀ t x d, Heights u t x d B →
      ∀ z ∈ Icc d (u.r t x),
      (∀ i, u.mixedK t x z i ≤ K) ∧ F (u.mixedK t x z) ≤ K ∧
      ∀ y ∈ Icc d (u.r t x), ∀ δ : ℝ, 0 ≤ δ →
        (∀ i, u.mixedK t x y i ≤ u.mixedK t x z i + δ) →
        F (u.mixedK t x y) ≤ F (u.mixedK t x z) + L * δ := by
  let D := Icc a b ×ˢ equator e
  have hd : IsCompact D := isCompact_Icc.prod (compact_equator e)
  let S := (fun p : (ℝ × E) × Fin n => u.k p.1.1 p.1.2 p.2) '' (D ×ˢ univ)
  have hc : IsCompact S := by
    have heq : S = ⋃ i, (fun p : ℝ × E => u.k p.1 p.2 i) '' D := by
      ext z
      simp only [S,mem_image,Prod.exists,mem_prod,mem_univ,and_true,mem_iUnion]
      grind
    rw [heq]
    exact isCompact_iUnion fun i => hd.image_of_continuousOn
      ((continuous_apply i).comp_continuousOn u.kc)
  have hn : S.Nonempty := (hne.prod univ_nonempty).image _
  obtain ⟨_,⟨⟨⟨t₀,x₀⟩,j⟩,h₀,rfl⟩,hmin⟩ := hc.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨m,_,hmax⟩ := hc.exists_isMaxOn hn continuous_id.continuousOn
  let A := u.k t₀ x₀ j / (1 + B*2)
  let C := m + (2*B^2*m + B^2*(B^2+2))*2
  have h₁ := u.convex _ h₀.1.1 _ h₀.1.2 j
  have hdv : 0 < 1+B*2 := by positivity
  have hs : u.k t₀ x₀ j ∈ S := ⟨((t₀,x₀),j),h₀,rfl⟩
  have hm : 0 ≤ m := h₁.trans (hmax hs)
  have ha : 0 ≤ A := div_nonneg h₁ hdv.le
  have hab : A ≤ C := calc
    A ≤ u.k t₀ x₀ j := div_le_self h₁ (by linarith)
    _ ≤ m := hmax hs
    _ ≤ C := le_add_of_nonneg_right (by positivity)
  let W : Set (Fin n → ℝ) := Icc (fun _ => A) (fun _ => C)
  have hw (v : Fin n → ℝ) (hv : v ∈ W) : 0 ≤ v := fun i => ha.trans (hv.1 i)
  have hr : (∀ v ∈ W, ∀ i, 0 < v i) ∨ ContDiffOn ℝ 1 F (Ici 0) := by
    rcases u.regular with hpos|hr
    · exact Or.inl fun v hv i => (div_pos (hpos _ h₀.1.1 _ h₀.1.2 j) hdv).trans_le (hv.1 i)
    · exact Or.inr hr
  have hw' : ∀ t x d, Heights u t x d B → ∀ z ∈ Icc d (u.r t x), u.mixedK t x z ∈ W := by
    intro t x d q z hz
    have mem (i : Fin n) : u.k t x i ∈ S := ⟨((t,x),i),⟨⟨q.time,q.base⟩,mem_univ _⟩,rfl⟩
    have hδ : u.r t x - z ≤ 2 := by linarith [hz.1,q.pos,q.half,pi_lt_four]
    constructor
    · intro i
      apply (div_le_iff₀ hdv).mpr
      have hh := q.lower_bound hz ⟨hz.1.trans hz.2,le_rfl⟩ hz.2 i
      rw [q.diagonal (hz.1.trans hz.2)] at hh
      refine (show u.k t₀ x₀ j ≤ u.k t x i from hmin (mem i)).trans (hh.trans ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ hB.le))
        (q.nonneg hz i)
    · intro i
      have hk : u.k t x i ≤ m := hmax (mem i)
      refine le_trans (csInf_le ⟨_,q.bounded hz i⟩ (q.upper_bound hz i)) ?_
      apply add_le_add hk
      exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) le_rfl)
        hδ (sub_nonneg.mpr hz.2) (by positivity)
  have hne' : W.Nonempty := ⟨fun _ => A,le_rfl,fun _ => hab⟩
  obtain ⟨L,K,hK,h₁,h₂,h₃⟩ := h.compact_lipschitz (show IsCompact W from isCompact_Icc)
    hne' continuous_id.continuousOn hw hr
  refine ⟨L,K,hK,?_⟩
  intro t x d q z hz
  have hwz := hw' _ _ _ q z hz
  exact ⟨h₁ _ hwz,h₂ _ hwz,fun y hy => h₃ _ (hw' _ _ _ q y hy) _ hwz⟩
end Graph
end AncientSphere

