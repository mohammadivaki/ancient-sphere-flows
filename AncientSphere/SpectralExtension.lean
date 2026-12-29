import AncientSphere.TraceExtension
import AncientSphere.Harnack
import AncientSphere.Speed

/-! # The speed as a function of the two fundamental forms in §4 -/

noncomputable section
open Set Filter Topology
open scoped ContDiff Matrix.Norms.Operator

namespace AncientSphere
open Variation Variation.Spectrum TraceExtension HarnackFlows

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {k : Fin n → ℝ} {W : Forms n}

private theorem admissible_near (ha : Admissible W) :
    ∀ᶠ B in 𝓝 W, Admissible B := by
  have hc : IsCompact (univ : Set (Orth n)) := isCompact_univ
  suffices hh : ∀ᶠ B in 𝓝 W, ∀ U ∈ (univ : Set (Orth n)), ∀ i, 0 < row U B i from
    hh.mono fun B h U => h U (mem_univ _)
  apply hc.eventually_forall_of_forall_eventually
  intro U _
  apply eventually_all.mpr
  intro i
  have hd : Continuous (fun z : Forms n × Orth n => row z.2 z.1 i) := by
    change Continuous (fun z : Forms n × Orth n =>
      (star (z.2 : Mat n) * Spectrum.shape z.1 * (z.2 : Mat n)) i i)
    have hh := (Spectrum.shape (n := n)).continuous_of_finiteDimensional
    fun_prop
  exact hd.continuousAt.eventually (lt_mem_nhds (ha U i))

private def raised (B : Forms n) := (metric B)⁻¹ * Spectrum.shape B

private theorem raised_smooth (hg : metric W = 1) : Smooth raised W := by
  let G := (metric (n := n)).toContinuousLinearMap
  let H := (Spectrum.shape (n := n)).toContinuousLinearMap
  have hw : IsUnit (G W) := by change IsUnit (metric W); rw [hg]; exact isUnit_one
  have ho : ∀ᶠ B in 𝓝 W, IsUnit (G B) :=
    G.continuous.continuousAt.eventually (Units.isOpen.mem_nhds hw)
  have he : raised (n := n) = fun B => Ring.inverse (G B) * H B := by
    funext B
    unfold raised
    rw [Matrix.nonsing_inv_eq_ringInverse]
    rfl
  rw [he]
  filter_upwards [ho] with B hB
  have hi : ContDiffAt ℝ ∞ Ring.inverse (G B) := contDiffAt_ringInverse ℝ hB.unit
  exact (hi.comp B G.contDiff.contDiffAt).mul H.contDiff.contDiffAt

private theorem raised_conj (A : OperatorCurvatureFn n (posCone n))
    (B : Forms n) (u : Fin n → ℝ) (hu : ∀ i, u i ≠ 0) :
    A.val (raised (rescale B u)) = A.val (raised B) := by
  let Q := Matrix.diagonal u
  have hQ : IsUnit Q := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hu i)))
  have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  have hm : metric (rescale B u) = Q * metric B * Q := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change u i * u j * B (false,i,j) = u i * B (false,i,j) * u j
    ring
  have hs : Spectrum.shape (rescale B u) = Q * Spectrum.shape B * Q := by
    ext i j
    simp [Q,Spectrum.shape,rescale,Matrix.mul_diagonal,Matrix.diagonal_mul]
    ring
  have hi' := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
  suffices he : raised (rescale B u) = Q⁻¹ * raised B * Q by
    rw [he,A.val_conj _ _ _ hi hi']
  rw [raised,raised,hm,hs,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q⁻¹ Q,hi',one_mul]

/-- Smooth symmetric functions of the principal curvatures extend locally
to functions of the fundamental forms. This uses (2.5) and (2.6) of the
Harnack paper, including at a repeated eigenvalue. -/
theorem spectral_extension (hF : Speed F) (hk : ∀ i, 0 < k i)
    (hg : metric W = 1) (hd : Spectrum.shape W = Matrix.diagonal k) :
    ∃ S : Forms n → ℝ, Smooth S W ∧ SpectralFormula S F W ∧
      ∀ᶠ B in 𝓝 W, ∀ d ∈ posCone n, TraceExtension.Principal B d → S B = F d := by
  have h : Invariant.Stable (posCone n) := fun _ hx σ i => hx (σ i)
  obtain ⟨A,_,_,ho,hA,he⟩ :=
    Invariant.eq_2_5_2_6 (f := F) (isOpen_posCone n) h (fun k _ => hF.symmetric k) hF.smooth
  have hi : raised W ∈ A.Ω := by
    simpa [raised,hg,hd] using (he k hk 1 1 (by simp) (by simp)).1
  have hr := raised_smooth hg
  have hc : Smooth (A.val ∘ raised) W := by
    filter_upwards [hr,hr.self_of_nhds.continuousAt.eventually (ho.mem_nhds hi)] with B hB hb
    exact (hA.contDiffAt (ho.mem_nhds hb)).comp B hB
  refine ⟨_,hc,⟨hc,⟨univ,univ_mem,fun B _ u hu _ => raised_conj A B u hu⟩,?_⟩,?_⟩
  · filter_upwards [admissible_near (admissible_of_diagonal hd hk)] with B hB
    intro hm U d hu
    have hh : metric B = 1 := by rw [← hg]; exact Matrix.ext hm
    have hp : d ∈ posCone n := by
      have hh' : row U B = d := by
        change Matrix.diag (rotated _ _) = _
        rw [hu,Matrix.diag_diagonal]
      exact hh' ▸ hB U
    rw [Function.comp_apply,raised,hh,inv_one,one_mul,recover hu]
    exact (he d hp _ _ U.property.1 U.property.2).2
  · apply Eventually.of_forall
    rintro B d hp ⟨hB,Q,hQ,hq⟩
    have hi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB)
    have hl := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
    have hr := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ)
    have hh : raised B = Q * Matrix.diagonal d * Q⁻¹ := by
      calc
        _ = (metric B)⁻¹ * (Spectrum.shape B * Q) * Q⁻¹ := by
          rw [Matrix.mul_assoc,Matrix.mul_assoc,hr,Matrix.mul_one]; rfl
        _ = _ := by rw [hq,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul]
    rw [Function.comp_apply,hh]
    exact (he d hp _ _ hl hr).2

end AncientSphere
