module

public import AncientSphere.Speed

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Speed
open Polynomial
variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a : Fin n → ℝ}
  {D : (Fin n → ℝ) →L[ℝ] ℝ}

private def dir (i : Fin n) : Fin n → ℝ := Pi.single i 1

private theorem equal_partials (h : Speed F) (ha : 0 ≤ a)
    (hd : HasFDerivWithinAt F D (Ici 0) a)
    (i j : Fin n) (hij : a i = a j) : D (dir i) = D (dir j) := by
  let f := fun (l : Fin n) (s : ℝ) => a + s • dir l
  have hd' (l : Fin n) : HasDerivWithinAt (F ∘ f l) (D (dir l)) (Ici 0) 0 := by
    have hu : HasDerivAt (f l) (dir l) 0 := by
      simpa [f] using (((hasDerivAt_id' (0:ℝ)).smul_const (dir l)).const_add a)
    have h₀ : f l 0 = a := by simp [f]
    rw [← h₀] at hd
    refine hd.comp_hasDerivWithinAt _ hu.hasDerivWithinAt ?_
    intro z hz
    have he : 0 ≤ dir l := by
      intro r
      simp only [dir,Pi.single_apply,Pi.zero_apply]
      split <;> norm_num
    exact add_nonneg ha (smul_nonneg (mem_Ici.mp hz) he)
  have he : F ∘ f i = F ∘ f j := by
    funext z
    have hs : f i z ∘ Equiv.swap i j = f j z := by
      funext l
      by_cases hl : l = i
      · subst l; by_cases hne : i = j <;> simp [f,dir,hij,hne,Ne.symm]
      by_cases hl' : l = j
      · subst l; simp [f,dir,hij]
      simp [f,dir,Equiv.swap_apply_def,hl,hl']
    simpa only [hs, Function.comp_apply] using (h.symmetric (f i z) (Equiv.swap i j)).symm
  rw [← (hd' i).derivWithin (uniqueDiffWithinAt_Ici _), he,
    (hd' j).derivWithin (uniqueDiffWithinAt_Ici _)]

private theorem primitive (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,rfl⟩ := hp
    obtain ⟨s,rfl⟩ := hq
    exact ⟨r+s,map_add _ _ _⟩
  | monomial m b =>
    refine ⟨monomial (m+1) (b/((m:ℝ)+1)),?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ (by positivity)]

private theorem fit (c : Fin n → ℝ) (hc : ∀ i j, a i = a j → c i = c j) :
    ∃ p : ℝ[X], ∀ i, (derivative p).eval (a i) = c i := by
  classical
  let S := Finset.univ.image a
  let b := fun y : ℝ => if h : ∃ i, a i = y then c h.choose else 0
  obtain ⟨p,hp⟩ := primitive (Lagrange.interpolate S id b)
  refine ⟨p,fun i => ?_⟩
  have hm : a i ∈ S := Finset.mem_image_of_mem a (Finset.mem_univ _)
  rw [hp]
  change eval (id (a i)) _ = _
  rw [Lagrange.eval_interpolate_at_node b (Function.injective_id.injOn) hm]
  have hi : ∃ j, a j = a i := ⟨i,rfl⟩
  simp only [b,dite_eq_left hi]
  exact hc _ _ hi.choose_spec

private def psum (p : ℝ[X]) (v : Fin n → ℝ) := ∑ i, p.eval (v i)

private theorem match_differential (p : ℝ[X])
    (hp : ∀ i, (derivative p).eval (a i) = D (dir i)) :
    HasFDerivAt (psum (n := n) p) D a := by
  have hg : DifferentiableAt ℝ (psum (n := n) p) a := by
    unfold psum
    exact DifferentiableAt.fun_sum fun i _ =>
      (p.hasDerivAt _).differentiableAt.comp a (differentiableAt_apply _ _)
  suffices h : fderiv ℝ (psum p) a = D by rw [← h]; exact hg.hasFDerivAt
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro i
  let f := fun s : ℝ => a + s • dir i
  have hf : HasDerivAt f (dir i) 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℝ)).smul_const (dir i)).const_add a)
  have hz : f 0 = a := by simp [f]
  have hg' := hg.hasFDerivAt
  rw [← hz] at hg'
  have h₁ := hg'.comp_hasDerivAt _ hf
  rw [hz] at h₁
  have h₂ : HasDerivAt (psum p ∘ f) (D (dir i)) 0 := by
    have he : psum p ∘ f = fun z => p.eval (z+a i) + ∑ j ∈ Finset.univ.erase i, p.eval (a j) := by
      funext z
      simp only [Function.comp_apply,psum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [f,dir,add_comm]
      apply Finset.sum_congr rfl
      intro j hj
      simp [f,dir,(Finset.mem_erase.mp hj).1]
    rw [he,← hp]
    simpa using ((p.hasDerivAt _).comp 0 ((hasDerivAt_id' (0:ℝ)).add_const (a i))).add_const
      (∑ j ∈ Finset.univ.erase i, p.eval (a j))
  simpa [dir] using h₁.unique h₂


private theorem psum_diff {k : ℝ → Fin n → ℝ} {S : Set ℝ} {y : ℝ}
    (ht : ∀ m : ℕ, DifferentiableWithinAt ℝ (fun z => ∑ i, (k z i)^m) S y)
    (p : ℝ[X]) : DifferentiableWithinAt ℝ (fun z => psum p (k z)) S y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [psum,eval_add,Finset.sum_add_distrib] using hp.fun_add hq
  | monomial m b =>
    simpa only [psum,eval_monomial,Finset.mul_sum] using (ht m).const_mul b

/-- At repeated eigenvalues the differential of a symmetric speed is constant
on each block of equal entries. Match it by a polynomial trace. The remainder
has zero derivative along a Lipschitz path, even at a crossing. -/
theorem spectral_derivative (h : Speed F) {k : ℝ → Fin n → ℝ}
    {S : Set ℝ} {y : ℝ} (hy : y ∈ S)
    (ha : MapsTo k S (Ici 0)) (hf : DifferentiableWithinAt ℝ F (Ici 0) (k y))
    {C : ℝ} (hl : ∀ z ∈ S, ‖k z - k y‖ ≤ C * ‖z-y‖)
    (ht : ∀ m : ℕ, DifferentiableWithinAt ℝ (fun z => ∑ i, (k z i)^m) S y) :
    DifferentiableWithinAt ℝ (fun z => F (k z)) S y := by
  let D := fderivWithin ℝ F (Ici 0) (k y)
  obtain ⟨p,hp⟩ := fit (fun i => D (dir i))
    (h.equal_partials (ha hy) hf.hasFDerivWithinAt)
  have hg := match_differential (D := D) p hp
  have hr : HasFDerivWithinAt (fun v => F v - psum p v) (0 : (Fin n → ℝ) →L[ℝ] ℝ)
      (Ici 0) (k y) := by
    simpa only [D,sub_self] using hf.hasFDerivWithinAt.fun_sub hg.hasFDerivWithinAt
  have ho : (fun z => k z - k y) =O[𝓝[S] y] (fun z => z-y) :=
    Asymptotics.isBigO_iff.mpr ⟨C,eventually_nhdsWithin_of_forall hl⟩
  have hc : Tendsto k (𝓝[S] y) (𝓝[Ici 0] (k y)) := by
    have hc' : ContinuousWithinAt k S y := by
      rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
      have h₀ : Tendsto (fun z : ℝ => z-y) (𝓝[S] y) (𝓝 (y-y)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.tendsto)).sub tendsto_const_nhds
      rw [sub_self] at h₀
      exact ho.trans_tendsto h₀
    exact hc'.tendsto_nhdsWithin ha
  have hz : HasDerivWithinAt (fun z => F (k z) - psum p (k z)) 0 S y := by
    rw [hasDerivWithinAt_iff_isLittleO]
    simpa [Function.comp_def] using
      ((hasFDerivWithinAt_iff_isLittleO.mp hr).comp_tendsto hc).trans_isBigO ho
  simpa only [sub_add_cancel] using hz.differentiableWithinAt.fun_add (psum_diff ht p)

end Speed
end AncientSphere
