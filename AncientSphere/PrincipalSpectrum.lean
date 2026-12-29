module

public import AncientSphere.Shape
public import AncientSphere.Graph

/-!
# The variational characterization in a principal frame

For the upper bound we use the first `i+1` principal directions. For the
reverse inequality every competing plane contains a unit vector orthogonal
to the first `i` principal directions.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {p m : E} {U : Fin n → E} {k : Fin n → ℝ}

/-- The quotient of the second and first fundamental forms. -/
def principalQuotient (U : Fin n → E) (k : Fin n → ℝ) (v : E) :=
  (∑ i, k i * ⟪v,U i⟫ ^ 2) / ‖v‖ ^ 2

theorem principalQuotient_smul (U : Fin n → E) (k : Fin n → ℝ)
    (v : E) (c : ℝ) (hc : 0 < c) : principalQuotient U k (c • v) = principalQuotient U k v := by
  have heq : (∑ i, k i * ⟪c • v,U i⟫ ^ 2) = c^2 * (∑ i, k i * ⟪v,U i⟫ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
    ring
  rw [principalQuotient,heq,norm_smul,Real.norm_of_nonneg hc.le,mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
  rfl

namespace TangentFrame

theorem parseval (h : TangentFrame p m U) {v : E}
    (hp : ⟪v,p⟫ = 0) (hm : ⟪m,v⟫ = 0) : ∑ i, ⟪v,U i⟫ ^ 2 = ‖v‖ ^ 2 := by
  have hp' : ⟪p,v⟫ = 0 := (real_inner_comm _ _).trans hp
  have hs : ⟪v,v⟫ = ⟪v,∑ i, ⟪v,U i⟫ • U i⟫ := congrArg (fun z => ⟪v,z⟫) (h.expand v hp' hm)
  rw [← real_inner_self_eq_norm_sq, hs, inner_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [real_inner_smul_right, sq])

private lemma low_plane (h : TangentFrame p m U) (i : Fin n) :
    ∃ V : Submodule ℝ E, Graph.plane p m i.val V ∧
      ∀ v ∈ V, ∀ j : Fin n, i < j → ⟪v,U j⟫ = 0 := by
  let f : Fin (i.val+1) → Fin n := Fin.castLE i.isLt
  let V := Submodule.span ℝ (range (U ∘ f))
  have hlin := (h.ortho.comp f (Fin.castLE_injective i.isLt)).linearIndependent
  have hd : Module.finrank ℝ V = i.val+1 := by
    simpa [V] using finrank_span_eq_card hlin
  have horth (a : E) (ha : ∀ l, ⟪a,U (f l)⟫ = 0) (v : E) (hv : v ∈ V) :
      ⟪a,v⟫ = 0 := by
    have le : V ≤ (Submodule.span ℝ {a})ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ha l)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (le hv)
  refine ⟨V,⟨hd,fun v hv => ⟨(real_inner_comm _ _).trans
    (horth p (fun _ => h.radial _) v hv),horth m (fun _ => h.normal _) v hv⟩⟩,?_⟩
  intro v hv j hj
  rw [real_inner_comm]
  apply horth _ _ v hv
  intro l
  have hle : f l ≤ i := Nat.le_of_lt_succ l.isLt
  exact h.ortho.inner_eq_zero (ne_of_gt (hle.trans_lt hj))

private lemma high_vector (U : Fin n → E) (i : Fin n)
    (V : Submodule ℝ E) (hd : Module.finrank ℝ V = i.val + 1) :
    ∃ v ∈ V, ‖v‖ = 1 ∧ ∀ j : Fin n, j < i → ⟪v,U j⟫ = 0 := by
  let L : V →ₗ[ℝ] (Fin i.val → ℝ) :=
    LinearMap.pi fun j => (innerₗ E (U (Fin.castLE i.isLt.le j))).comp V.subtype
  have hk : LinearMap.ker L ≠ ⊥ := by
    intro hker
    have hc := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
    rw [hd,Module.finrank_pi,Fintype.card_fin] at hc
    exact (Nat.not_succ_le_self _) hc
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hpos : 0 < ‖(v:E)‖ := norm_pos_iff.mpr (fun hz => hne (Subtype.ext hz))
  refine ⟨‖(v:E)‖⁻¹ • (v:E),V.smul_mem _ v.property,by simp [norm_smul,hpos.ne'],?_⟩
  intro j hj
  have hzero : ⟪U j,(v:E)⟫ = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) (show Fin i.val from ⟨j.val,hj⟩)
  rw [real_inner_smul_left, real_inner_comm, hzero, mul_zero]

/-- The ordered principal curvatures satisfy the Courant–Fischer characterization. -/
theorem spectrum (h : TangentFrame p m U) (hk : Monotone k) :
    Graph.spectrum p m (principalQuotient U k) k := by
  intro i
  constructor
  · obtain ⟨V,hV,hzero⟩ := h.low_plane i
    refine ⟨V,hV,?_⟩
    intro v hv hn
    obtain ⟨hp,hm⟩ := hV.2 v hv
    have hs := h.parseval hp hm
    rw [hn,one_pow] at hs
    rw [principalQuotient,hn,one_pow,div_one]
    calc
      _ ≤ ∑ j, k i * ⟪v,U j⟫ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rcases le_or_gt j i with hj | hj
        · exact mul_le_mul_of_nonneg_right (hk hj) (sq_nonneg _)
        · simp [hzero v hv j hj]
      _ = k i := by rw [← Finset.mul_sum,hs,mul_one]
  · intro V hV
    obtain ⟨v,hv,hn,hzero⟩ := high_vector U i V hV.1
    refine ⟨v,hv,hn,?_⟩
    obtain ⟨hp,hm⟩ := hV.2 v hv
    have hs := h.parseval hp hm
    rw [hn,one_pow] at hs
    rw [principalQuotient,hn,one_pow,div_one]
    calc
      k i = ∑ j, k i * ⟪v,U j⟫ ^ 2 := by rw [← Finset.mul_sum,hs,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rcases le_or_gt i j with hj | hj
        · exact mul_le_mul_of_nonneg_right (hk hj) (sq_nonneg _)
        · simp [hzero j hj]

end TangentFrame
end AncientSphere
