module

public import AncientSphere.Strict

/-!
# Convexity of the speed on second fundamental forms

The Hessian sign used in §4 is deduced from convexity of the symmetric
function of principal curvatures. In a rotated frame the diagonal is a
doubly stochastic average of the eigenvalues. Birkhoff's theorem and
Jensen's inequality then give the comparison in this frame.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Variation

open Pinching

variable {n : ℕ} {σ : ℝ} {F : (Fin n → ℝ) → ℝ}

namespace Spectrum

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Orth (n : ℕ) := unitary (Mat n)

def rotated (A : Mat n) (U : Orth n) := star (U : Mat n) * A * (U : Mat n)
def entries (U : Orth n) : Mat n := Matrix.of fun i j => U.val i j ^ 2

theorem entries_stochastic (U : Orth n) : entries U ∈ doublyStochastic ℝ (Fin n) := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => sq_nonneg _,?_,?_⟩
  · intro i
    have hh := congrArg (fun A : Mat n => A i i) (show (U : Mat n) * star (U : Mat n) = 1 from U.property.2)
    simpa [entries,Matrix.mul_apply,star_eq_conjTranspose,pow_two] using hh
  · intro i
    have hh := congrArg (fun A : Mat n => A i i) (show star (U : Mat n) * (U : Mat n) = 1 from U.property.1)
    simpa [entries,Matrix.mul_apply,star_eq_conjTranspose,pow_two] using hh

theorem doubly_stochastic_pos {A : Mat n} (hA : A ∈ doublyStochastic ℝ (Fin n))
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) (i : Fin n) : 0 < (A *ᵥ k) i := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < A i j := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) fun j _ => h j
    rw [sum_row_of_mem_doublyStochastic hA i] at hh
    exact one_pos.not_ge hh
  exact Finset.sum_pos' (f := fun j => A i j * k j)
    (fun j _ => mul_nonneg (nonneg_of_mem_doublyStochastic hA) (hk j).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (hk j)⟩

theorem jensen (H : NormalizedSpeed σ F) {A : Mat n}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) :
    σ * F (A *ᵥ k) ≤ σ * F k := by
  obtain ⟨w,hw,hw',hw''⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  have hh := H.convex.map_sum_le (p := fun e : Equiv.Perm (Fin n) => k ∘ e)
    (fun e _ => hw e) hw' (fun e _ i => hk _)
  rw [← hw'',sum_mulVec]
  simp only [smul_mulVec,permMatrix_mulVec]
  simpa only [H.symmetric k hk,smul_eq_mul,← Finset.sum_mul,hw',one_mul] using hh

/-- Orthogonal diagonalization, with no choice of a smooth eigenframe. -/
theorem diagonalize {A : Mat n} (hA : A.IsHermitian) :
    ∃ (U : Orth n) (k : Fin n → ℝ), rotated A U = diagonal k := by
  refine ⟨hA.eigenvectorUnitary,hA.eigenvalues,?_⟩
  simpa [rotated,Unitary.conjStarAlgAut_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary

theorem recover {A : Mat n} {U : Orth n} {k : Fin n → ℝ}
    (h : rotated A U = diagonal k) :
    A = (U : Mat n) * diagonal k * star (U : Mat n) := by
  have he : (U : Mat n) * star (U : Mat n) = 1 := U.property.2
  rw [← h,rotated,← mul_assoc,← mul_assoc,he,one_mul,mul_assoc,he,mul_one]

/-- Diagonal in any other orthogonal basis. -/
theorem diag_rotated {A : Mat n} {U : Orth n} {k : Fin n → ℝ}
    (h : rotated A U = diagonal k) (V : Orth n) :
    diag (rotated A V) = entries (star V * U) *ᵥ k := by
  have he : rotated A V = ((star V * U : Orth n) : Mat n) * diagonal k *
      star ((star V * U : Orth n) : Mat n) := by
    rw [recover h,rotated]
    simp [mul_assoc]
  rw [he]
  ext i
  rw [diag_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,entries,Matrix.of_apply,
    star_eq_conjTranspose,conjTranspose_apply,star_trivial,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  ring


/-- Only symmetric forms occur geometrically. The symmetric part defines
the same operator on an ambient vector space of arbitrary entries. -/
def shape : Forms n →ₗ[ℝ] Mat n where
  toFun W := Matrix.of fun i j => (W (true,i,j) + W (true,j,i)) / 2
  map_add' A B := by ext i j; simp; ring
  map_smul' c A := by ext i j; simp; ring

theorem hermitian (W : Forms n) : (shape W).IsHermitian := by
  ext i j
  simp [shape,add_comm]

def row (U : Orth n) : Forms n →ₗ[ℝ] (Fin n → ℝ) where
  toFun W := diag (rotated (shape W) U)
  map_add' A B := by simp [rotated,mul_add,add_mul]
  map_smul' c A := by simp [rotated]

def Admissible (W : Forms n) : Prop := ∀ U : Orth n, ∀ i, 0 < row U W i

theorem admissible_of_diagonal {W : Forms n} {k : Fin n → ℝ}
    (hd : shape W = diagonal k) (hk : ∀ i, 0 < k i) : Admissible W := by
  intro U i
  have he : rotated (shape W) 1 = diagonal k := by simpa [rotated] using hd
  change 0 < diag (rotated (shape W) U) i
  rw [diag_rotated he]
  exact doubly_stochastic_pos (entries_stochastic _) hk i

private theorem affine_row {A : Mat n} (hA : A ∈ doublyStochastic ℝ (Fin n))
    (d : Fin n → ℝ) (i : Fin n) (a b : ℝ) :
    (A *ᵥ fun j => a + b*d j) i = a + b*(A *ᵥ d) i := by
  simp only [mulVec,dotProduct,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    sum_row_of_mem_doublyStochastic hA i,one_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem admissible_along {W : Forms n} (ha : Admissible W) (A : Forms n) :
    ∀ᶠ z : ℝ in 𝓝 0, Admissible (W + z • A) := by
  obtain ⟨U,k,hU⟩ := diagonalize (hermitian W)
  obtain ⟨V,d,hV⟩ := diagonalize (hermitian A)
  have he : row U W = k := by change diag (rotated _ _) = _; rw [hU,diag_diagonal]
  have hk : ∀ i, 0 < k i := he ▸ ha U
  have hh : ∀ᶠ z : ℝ in 𝓝 0, ∀ i j, 0 < k i + z*d j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : Continuous (fun z : ℝ => k i + z*d j) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hk i))
  filter_upwards [hh] with z hz
  intro Q i
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h₁ : row Q W = entries (star Q * U) *ᵥ k := diag_rotated hU Q
  have h₂ : row Q A = entries (star Q * V) *ᵥ d := diag_rotated hV Q
  rw [h₁,h₂]
  let a := z * (entries (star Q * V) *ᵥ d) i
  have hpos (j) : 0 < a + 1 * k j := by
    have hh' := doubly_stochastic_pos (entries_stochastic (star Q * V)) (hz j) i
    rw [affine_row (entries_stochastic _)] at hh'
    rw [one_mul,add_comm]
    exact hh'
  have h := doubly_stochastic_pos (entries_stochastic (star Q * U)) hpos i
  rw [affine_row (entries_stochastic _),one_mul,add_comm] at h
  exact h

/-- The speed agrees with the symmetric scalar function of the principal
curvatures in each orthogonal eigenbasis. -/
def Represents (F : (Fin n → ℝ) → ℝ) (S : Forms n → ℝ) (W : Forms n) :=
  ∀ (U : Orth n) (k : Fin n → ℝ), rotated (shape W) U = diagonal k →
    (∀ i, 0 < k i) → S W = F k

variable {W : Forms n} {S : Forms n → ℝ}

theorem diagonal_value (ha : Admissible W) (h : Represents F S W) :
    ∃ U, S W = F (row U W) := by
  obtain ⟨U,k,hU⟩ := diagonalize (hermitian W)
  have he : row U W = k := by change diag (rotated _ _) = _; rw [hU,diag_diagonal]
  exact ⟨U,he.symm ▸ h U k hU (he ▸ ha U)⟩

theorem diagonal_bound (H : NormalizedSpeed σ F) (ha : Admissible W)
    (h : Represents F S W) (V : Orth n) : σ * F (row V W) ≤ σ * S W := by
  obtain ⟨U,k,hU⟩ := diagonalize (hermitian W)
  have he : row U W = k := by change diag (rotated _ _) = _; rw [hU,diag_diagonal]
  have hk : ∀ i, 0 < k i := he ▸ ha U
  change σ * F (diag (rotated (shape W) V)) ≤ _
  rw [diag_rotated hU,h U k hU hk]
  exact jensen H (entries_stochastic _) hk

theorem convex_line (H : NormalizedSpeed σ F) (A : Forms n)
    {r : ℝ} (ha : ∀ z ∈ Ioo (-r) r, Admissible (W + z • A) ∧ Represents F S (W + z • A)) :
    ConvexOn ℝ (Ioo (-r) r) (fun z : ℝ => σ * S (W + z • A)) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b h₁ h₂ hab
  obtain ⟨px,rx⟩ := ha x hx
  obtain ⟨py,ry⟩ := ha y hy
  obtain ⟨pz,rz⟩ := ha _ (convex_Ioo _ _ hx hy h₁ h₂ hab)
  obtain ⟨U,hU⟩ := diagonal_value pz rz
  have he : W + (a • x + b • y) • A = a • (W + x • A) + b • (W + y • A) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,add_smul,smul_assoc,smul_assoc]
  dsimp only
  rw [hU,he,map_add,map_smul,map_smul]
  refine (H.convex.2 (px U) (py U) h₁ h₂ hab).trans ?_
  exact add_le_add (smul_le_smul_of_nonneg_left (diagonal_bound H px rx U) h₁)
    (smul_le_smul_of_nonneg_left (diagonal_bound H py ry U) h₂)


def LocalRepresentation (F : (Fin n → ℝ) → ℝ) (S : Forms n → ℝ) (W : Forms n) :=
  ∀ᶠ B in 𝓝 W, (∀ i j, B (false,i,j) = W (false,i,j)) → Represents F S B

theorem convex_profile (H : NormalizedSpeed σ F)
    (ha : Admissible W) (hs : Smooth S W) (h : LocalRepresentation F S W)
    (A : Forms n) (hA : ∀ i j, A (false,i,j) = 0) :
    ∃ c : ℝ, 0 < c ∧ ConvexOn ℝ (Ioo (-c) c) (fun z : ℝ => σ * S (W + z • A)) ∧
      ∀ z ∈ Ioo (-c) c, DifferentiableAt ℝ (fun z : ℝ => σ * S (W + z • A)) z := by
  let l := fun z : ℝ => W + z • A
  have hd : Differentiable ℝ l := by unfold l; fun_prop
  have ht : Tendsto l (𝓝 0) (𝓝 W) := by simpa [l] using hd.continuous.tendsto 0
  have hh : ∀ᶠ z : ℝ in 𝓝 0, (Admissible (l z) ∧ Represents F S (l z)) ∧
      DifferentiableAt ℝ (fun z : ℝ => σ * S (W + z • A)) z := by
    filter_upwards [admissible_along ha A,
      ht.eventually hs,ht.eventually h] with z hz hs' h'
    exact ⟨⟨hz,h' (by simp [l,hA])⟩,((hs'.differentiableAt (by simp)).comp z (hd z)).const_mul _⟩
  obtain ⟨c,hc,hc'⟩ := Metric.mem_nhds_iff.mp hh
  have hsub : Ioo (-c) c ⊆ Metric.ball (0:ℝ) c := by simp [Metric.ball,abs_lt,Ioo]
  exact ⟨c,hc,convex_line H _ (fun z hz => (hc' (hsub hz)).1),fun z hz => (hc' (hsub hz)).2⟩

theorem diag_shape (k : Fin n → ℝ) : shape (diagForm k) = diagonal k := by
  ext i j
  by_cases h : i = j
  · subst i
    simp [shape,diagForm]
  simp [shape,diagForm,h,Ne.symm h]

theorem signed_hessian (H : NormalizedSpeed σ F)
    (ha : Admissible W) (hs : Smooth S W) (h : LocalRepresentation F S W)
    (A : Forms n) (hA : ∀ i j, A (false,i,j) = 0) :
    0 ≤ σ * D2 A S W := by
  obtain ⟨_,hc,hcv,hd⟩ := convex_profile H ha hs h A hA
  exact second_variation_nonneg hc hcv hd (signed_line_second A hs σ)

/-- On the boundary of the curvature cone, only the sign of the second
derivative at the base point is needed. Approximate the form by adding
ε times the metric, keeping the metric fixed. -/
theorem signed_hessian_closure (H : NormalizedSpeed σ F)
    {k : Fin n → ℝ} (hd : shape W = diagonal k) (hk : ∀ i, 0 ≤ k i)
    (hs : Smooth S W) (h : LocalRepresentation F S W)
    (A : Forms n) (hA : ∀ i j, A (false,i,j) = 0) :
    0 ≤ σ * D2 A S W := by
  let l := fun z : ℝ => W + z • diagForm (1 : Fin n → ℝ)
  have ht : Tendsto l (𝓝[>] 0) (𝓝 W) := by
    have hc : Continuous l := by unfold l; fun_prop
    simpa [l] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply ge_of_tendsto (((hs.d A).d A).diff.continuousAt.tendsto.comp ht |>.const_mul σ)
  filter_upwards [self_mem_nhdsWithin,ht.eventually hs.eventually_nhds,
    ht.eventually h.eventually_nhds] with z hz hS hR
  change 0 < z at hz
  have hdiag : shape (l z) = Matrix.diagonal (k + z • (1 : Fin n → ℝ)) := by
    rw [show l z = _ from rfl,map_add,map_smul,hd,diag_shape]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hpos : ∀ i, 0 < (k + z • (1 : Fin n → ℝ)) i := by
    intro i
    simpa using add_pos_of_nonneg_of_pos (hk i) hz
  apply signed_hessian H (admissible_of_diagonal hdiag hpos) hS _ _ hA
  filter_upwards [hR] with B hB
  exact fun h' => hB (fun i j => by simpa [l,diagForm] using h' i j)

end Spectrum


section linearization

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X N : V → E} {x T : V} {v : Fin n → V}
    {f : V → ℝ} {k : Fin n → ℝ} {h : Fin n → V → ℝ}

theorem Frame.entries (B : Frame X N x T v f k h)
    (b : Bool) (i j : Fin n) : forms X N v x (b,i,j) =
      if i = j then (if b then k i else 1) else 0 := by
  cases b
  · exact B.orthogonal i j
  change ⟪N x,D (v i) (D (v j) X) x⟫ = _
  rw [B.gauss]
  by_cases he : j = i
  · subst j
    simp only [ite_true]
    rw [inner_add_right,inner_neg_right,real_inner_smul_right,
      B.radial.self_of_nhds,B.normal.self_of_nhds]
    simp
  simp [he,Ne.symm he]

namespace Spectrum

theorem principal_shape (B : Frame X N x T v f k h) :
    shape (forms X N v x) = Matrix.diagonal k := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [shape,B.entries]
  simp [shape,B.entries,he,Ne.symm he]

def rescale (B : Forms n) (u : Fin n → ℝ) : Forms n :=
  fun p => u p.2.1 * u p.2.2 * B p

/-- Smooth local representation on pairs of forms. Scaling the coordinate
vectors preserves generalized eigenvalues. The last condition is the
spectral definition with the metric fixed at the identity. -/
structure SpectralFormula (S : Forms n → ℝ) (F : (Fin n → ℝ) → ℝ) (W : Forms n) : Prop where
  smooth : Smooth S W
  invariant : ∃ O ∈ 𝓝 W, ∀ B ∈ O, ∀ u, (∀ i, u i ≠ (0:ℝ)) → rescale B u ∈ O →
    S (rescale B u) = S B
  evaluate : ∀ᶠ B in 𝓝 W, (∀ i j, B (false,i,j) = W (false,i,j)) →
    ∀ (U : Orth n) (d : Fin n → ℝ), rotated (shape B) U = Matrix.diagonal d → S B = F d

variable {S : Forms n → ℝ} {W : Forms n}

theorem SpectralFormula.represents (P : SpectralFormula S F W) : LocalRepresentation F S W :=
  P.evaluate.mono fun _ h hh U d he _ => h hh U d he

theorem SpectralFormula.diagonal (P : SpectralFormula S F W)
    (hW : shape W = Matrix.diagonal k) (u : Fin n → ℝ) :
    ∀ᶠ z : ℝ in 𝓝 0, F (k + z • u) = S (W + z • diagForm u) := by
  have ht : Tendsto (fun z : ℝ => W + z • diagForm u) (𝓝 0) (𝓝 W) := by
    simpa using (show Continuous (fun z : ℝ => W + z • diagForm u) by fun_prop).tendsto 0
  filter_upwards [ht.eventually P.evaluate] with z hz
  symm
  apply hz (by simp [diagForm]) 1
  simp [rotated,hW,diag_shape]
  ext i j
  by_cases he : i = j <;> simp [he]

private theorem tendsto_line (W A : Forms n) :
    Tendsto (fun z : ℝ => W + z • A) (𝓝 0) (𝓝 W) := by
  simpa using (show Continuous (fun z : ℝ => W + z • A) by fun_prop).tendsto 0

def entry (b : Bool) (i j : Fin n) : Forms n := Pi.single (b,i,j) 1

/-- Reversing one basis vector shows the off-diagonal terms vanish. -/
theorem off_diagonal (B : Frame X N x T v f k h)
    (P : SpectralFormula S F (forms X N v x))
    (b : Bool) (i j : Fin n) (hij : i ≠ j) : D (entry b i j) S (forms X N v x) = 0 := by
  let W := forms X N v x
  let A := entry b i j
  let u := fun l => if l = i then (-1:ℝ) else 1
  have hu : ∀ l, u l ≠ 0 := by intro l; unfold u; split <;> norm_num
  have he (z : ℝ) : rescale (W + z • A) u = W + z • (-A) := by
    ext ⟨c,l,m⟩
    by_cases hc : (c,l,m) = (b,i,j)
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hc |>.imp_right Prod.mk.inj
      simp [rescale,W,A,B.entries,hij,Ne.symm hij,u,entry]
    simp only [rescale,W,A,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,entry,
      Pi.single_eq_of_ne hc,B.entries,smul_eq_mul,neg_zero,mul_zero,add_zero]
    by_cases hl : l = m
    · subst m
      unfold u
      split <;> simp
    simp [hl]
  obtain ⟨O,hO,hinv⟩ := P.invariant
  have hh : (fun z : ℝ => S (W + z • (-A))) =ᶠ[𝓝 0] fun z => S (W + z • A) := by
    filter_upwards [(tendsto_line W A) hO,(tendsto_line W (-A)) hO] with z hz hz'
    exact (congrArg S (he z).symm).trans (hinv _ hz u hu ((he z).symm ▸ hz'))
  have h₁ := line_derivative (r := 0) A P.smooth.diff
  have h₂ := line_derivative (r := 0) (-A) P.smooth.diff
  simp only [sub_zero] at h₁ h₂
  have hz := h₂.unique (h₁.congr_of_eventuallyEq hh)
  change D (-A) S W = D A S W at hz
  rw [D,map_neg] at hz
  exact eq_zero_of_neg_eq hz


def weight (S : Forms n → ℝ) (W : Forms n) (i : Fin n) :=
  D (entry true i i) S W

/-- The diagonal metric derivative is obtained by rescaling the
corresponding basis vector. -/
theorem metric_derivative (B : Frame X N x T v f k h)
    (P : SpectralFormula S F (forms X N v x)) (i : Fin n) :
    D (entry false i i) S (forms X N v x) = -k i * weight S (forms X N v x) i := by
  let W := forms X N v x
  let A := entry false i i + k i • entry true i i
  let u := fun z : ℝ => fun l => if l = i then Real.sqrt (1+z) else 1
  have he (z) (hz : -1 < z) : rescale W (u z) = W + z • A := by
    ext ⟨b,l,m⟩
    by_cases hl : l = m
    · subst m
      by_cases hi : l = i
      · subst l
        cases b <;> simp [W,B.entries,rescale,A,entry,u,← sq,
          Real.sq_sqrt (show 0 ≤ 1+z by linarith)]
        ring
      simp [W,B.entries,rescale,A,entry,u,hi]
    by_cases hi : l = i
    · subst l
      simp [W,B.entries,rescale,A,entry,u,hl,Ne.symm hl]
    simp [W,B.entries,rescale,A,entry,u,hl,hi]
  obtain ⟨O,hO,hinv⟩ := P.invariant
  have hh : (fun z : ℝ => S (W + z • A)) =ᶠ[𝓝 0] fun _ => S W := by
    filter_upwards [(tendsto_line W A) hO,lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)]
      with z hz hz'
    have hu : ∀ l, u z l ≠ 0 := by
      intro l
      unfold u
      split
      · exact (Real.sqrt_pos.mpr (by linarith : 0 < 1+z)).ne'
      exact one_ne_zero
    exact (congrArg S (he z hz').symm).trans
      (hinv _ (mem_of_mem_nhds hO) _ hu ((he z hz').symm ▸ hz))
  have hd := line_derivative (r := 0) A P.smooth.diff
  simp only [sub_zero] at hd
  have hz := hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hh)
  change D A S W = 0 at hz
  rw [D,show A = _ from rfl,map_add,map_smul,smul_eq_mul] at hz
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left hz

theorem linearization (B : Frame X N x T v f k h)
    (P : SpectralFormula S F (forms X N v x)) (U : Forms n) :
    D U S (forms X N v x) = ∑ i, weight S (forms X N v x) i *
      (U (true,i,i) - k i * U (false,i,i)) := by
  let W := forms X N v x
  let d := fderiv ℝ S W
  have he : U = ∑ p, U p • entry p.1 p.2.1 p.2.2 := by
    ext q
    simp [entry,Pi.single_apply]
  have hsum (b : Bool) (i : Fin n) :
      ∑ j, U (b,i,j) * d (entry b i j) = U (b,i,i) * d (entry b i i) := by
    refine Finset.sum_eq_single i ?_ (by simp)
    intro j _ hj
    have hh : d (entry b i j) = 0 := off_diagonal B P _ _ _ (Ne.symm hj)
    rw [hh,mul_zero]
  change d U = _
  conv_lhs => rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,Fintype.sum_prod_type,Fintype.sum_bool,hsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : d (entry true i i) = weight S W i := rfl
  have h₂ : d (entry false i i) = -k i * weight S W i := metric_derivative B P _
  rw [h₁,h₂]
  unfold W
  ring


/-- The derivative in a coordinate direction is the corresponding
weight of the linearization. -/
theorem derivative (B : Frame X N x T v f k h)
    (P : SpectralFormula S F (forms X N v x)) (i : Fin n) :
    HasDerivAt (fun z : ℝ => F (k + z • Pi.single i 1)) (weight S (forms X N v x) i) 0 := by
  have he : diagForm (Pi.single i (1:ℝ)) = entry true i i := by
    ext ⟨b,l,m⟩
    cases b
    · simp [diagForm,entry]
    by_cases h : l = m
    · subst m
      simp [diagForm,entry,Pi.single_apply]
    by_cases hi : l = i
    · subst l
      simp [diagForm,entry,h,Ne.symm h]
    simp [diagForm,entry,h,hi]
  have hd := line_derivative (r := 0) (entry true i i) P.smooth.diff
  simp only [sub_zero] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hh := P.diagonal (principal_shape B) (Pi.single i 1)
  rw [he] at hh
  exact hh

end Spectrum
end linearization

open Spectrum

/-- Strict monotonicity of the scalar speed on an admissible tuple. -/
def IncreasingAt (F : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ) : Prop :=
  ∀ i, 0 < deriv (fun z : ℝ => F (k + z • Pi.single i 1)) 0

/-- The principal frame and the definition of its speed. The coefficients
of the linearization are not among the data. -/
structure SpectralData (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : (Fin n → ℝ) → ℝ) (k : Fin n → ℝ) where
  X : V → E
  N : V → E
  x : V
  T : V
  v : Fin n → V
  f : V → ℝ
  h : Fin n → V → ℝ
  S : Forms n → ℝ
  frame : Frame X N x T v f k h
  formula : SpectralFormula S F (forms X N v x)
  represent : f =ᶠ[𝓝 x] S ∘ forms X N v

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : Fin n → ℝ}

namespace SpectralData

variable (P : SpectralData V E F k)

def a := weight P.S (forms P.X P.N P.v P.x)

theorem weight_pos (hm : IncreasingAt F k) (i : Fin n) : 0 < P.a i :=
  (hm i).trans_eq (Spectrum.derivative P.frame P.formula i).deriv

theorem speed : Spectral P.X P.N P.x P.v P.f k P.a P.S :=
  ⟨P.formula.smooth,P.represent,Spectrum.linearization P.frame P.formula⟩

theorem diagonal (u : Fin n → ℝ) : ∀ᶠ z : ℝ in 𝓝 0,
    F (k + z • u) = P.S (forms P.X P.N P.v P.x + z • diagForm u) :=
  P.formula.diagonal (principal_shape P.frame) u

theorem convex (H : NormalizedSpeed σ F) (hk : ∀ i, 0 < k i)
    (U : Forms n) (hu : ∀ i j, U (false,i,j) = 0) :
    ∃ c : ℝ, 0 < c ∧ ConvexOn ℝ (Ioo (-c) c)
      (fun z : ℝ => σ * P.S (forms P.X P.N P.v P.x + z • U)) ∧
      ∀ z ∈ Ioo (-c) c, DifferentiableAt ℝ
        (fun z : ℝ => σ * P.S (forms P.X P.N P.v P.x + z • U)) z :=
  convex_profile H (admissible_of_diagonal (principal_shape P.frame) hk) P.formula.smooth
    P.formula.represents U hu

theorem hessian (H : NormalizedSpeed σ F) (hk : ∀ i, 0 ≤ k i) (j : Fin n) :
    0 ≤ σ * hessianTerm P.X P.N P.x P.v P.S j :=
  signed_hessian_closure H (principal_shape P.frame) hk P.formula.smooth
    P.formula.represents _ (fun i l => P.frame.metric_spatial i l j)

end SpectralData

variable {Y : Type*} {κ : ℝ → Y → Fin n → ℝ} {r : ℝ → Y → ℝ} {t : ℝ} {y : Y}

/-- A principal frame at a normal curvature extremum. -/
structure SpectralJet (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : (Fin n → ℝ) → ℝ) (κ : ℝ → Y → Fin n → ℝ) (r : ℝ → Y → ℝ) (t : ℝ) (y : Y)
    extends SpectralData V E F (κ t y) where
  j : Fin n
  γ : Fin n → ℝ → Y
  center : ∀ i, γ i 0 = y
  timeH : (fun s => r s y) =ᶠ[𝓝 t] fun s => h j (x + (s-t) • T)
  timeF : (fun s => F (κ s y)) =ᶠ[𝓝 t] fun s => f (x + (s-t) • T)
  spaceH : ∀ i, (fun z => r t (γ i z)) =ᶠ[𝓝 0] fun z => h j (x + z • v i)
  spaceF : ∀ i, (fun z => F (κ t (γ i z))) =ᶠ[𝓝 0] fun z => f (x + z • v i)

namespace SpectralJet

variable (P : SpectralJet V E F κ r t y)

def principal (H : NormalizedSpeed σ F) (hk : ∀ i, 0 < κ t y i)
    (hm : IncreasingAt F (κ t y)) : PrincipalJet V E σ F κ r t y :=
  ⟨P.X,P.N,P.x,P.T,P.v,P.f,P.h,P.a,P.S,P.j,P.γ,P.center,P.frame,P.speed,
    fun i => (P.weight_pos hm i).le,P.diagonal,P.convex H hk,P.timeH,P.timeF,P.spaceH,P.spaceF⟩


include P in
/-- In Remark 4.3 nonnegative curvatures can lie on the boundary of the
cone. The Hessian sign is obtained by continuity there, without assuming
convexity of an extension outside the cone. -/
theorem at_zero [NeZero n] (H : NormalizedSpeed 1 F)
    (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k)
    (ht : t < 0) (hk : ∀ i, 0 ≤ κ t y i)
    (hm : IncreasingAt F (κ t y)) (hr : ∀ τ < 0, ∀ z, 0 ≤ r τ z)
    (hf : 0 < F (κ t y)) (h0 : r t y = 0) : False := by
  have ht' : IsLocalMin (fun τ => r τ y) t := by
    filter_upwards [gt_mem_nhds ht] with τ hτ
    exact h0.le.trans (hr _ hτ _)
  have he := ht'.hasDerivAt_eq_zero
    ((line_derivative P.T (P.frame.smoothH P.j).diff).congr_of_eventuallyEq P.timeH)
  have hd : 0 ≤ boxAt P.a P.v (P.h P.j) P.x := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (P.weight_pos hm i).le
    obtain ⟨hs,heq⟩ := line_second _ (P.frame.smoothH P.j) (P.spaceH i)
    let g := fun z => r t (P.γ i z)
    have h : ∀ z, -g z ≤ -g 0 := by
      intro z
      simp only [g,P.center,h0,neg_le_neg_iff]
      exact hr _ ht _
    have hh : HasDerivAt (deriv (-g)) (-deriv (deriv g) 0) 0 := by
      refine hs.diff'.hasDerivAt.neg.congr_of_eventuallyEq ?_
      filter_upwards [hs.diff] with z hz
      exact hz.hasDerivAt.neg.deriv
    rw [← heq]
    exact neg_nonpos.mp (second_at_max h (hs.diff.mono fun _ hz => hz.neg) hh)
  have hB := P.hessian H hk P.j
  have htrace : HasDerivAt (fun z : ℝ => F (κ t y + z • (1 : Fin n → ℝ))) (∑ i, P.a i) 0 := by
    simpa using P.speed.scalar_derivative (F := F) 1 (P.diagonal 1)
  have hR := Strict.reaction H hc hk (m := 0) le_rfl hk htrace
    (P.speed.scalar_derivative (F := F) _ (P.diagonal _)) hf
  have hspeed : P.f P.x = F (κ t y) := by simpa using P.timeF.eq_of_nhds.symm
  have hj : κ t y P.j = 0 := by
    simpa [P.frame.principal,h0] using P.timeH.eq_of_nhds.symm
  rw [eq_2_1 P.frame P.speed] at he
  rw [hspeed,hj] at he
  linarith

end SpectralJet


variable {D' : Type*} [NormedAddCommGroup D'] [InnerProductSpace ℝ D']

/-- The change from a principal frame to fixed local coordinates. -/
structure SpectralCoordinates (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : (Fin n → ℝ) → ℝ) (k : ℝ → D' → Fin n → ℝ) (t : ℝ) (z : D')
    extends SpectralData V E F (k t z) where
  β : V → D'
  center : β x = z
  regular : Smooth β x
  span : ∀ d : D', d ≠ 0 → ∃ i, ⟪d,D (v i) β x⟫ ≠ 0
  smooth : Smooth (F ∘ k t) z
  timeF : (fun s => F (k s z)) =ᶠ[𝓝 t] fun s => f (x + (s-t) • T)
  spaceF : ∀ i, ∀ᶠ r : ℝ in 𝓝 0, f (x + r • v i) = F (k t (β (x + r • v i)))

def SpectralCoordinates.frameInChart {k : ℝ → D' → Fin n → ℝ} {z : D'}
    (P : SpectralCoordinates V E F k t z)
    (hm : IncreasingAt F (k t z)) : Strict.CoordinateFrame V E F k t z :=
  ⟨P.X,P.N,P.x,P.T,P.v,P.f,P.h,P.a,P.S,P.frame,P.speed,P.diagonal,P.weight_pos hm,
    P.β,P.center,P.regular,P.span,P.smooth,P.timeF,P.spaceF⟩

variable [TopologicalSpace Y]

/-- Fixed material chart with continuous coefficients of the principal
operator. The local frames need not depend continuously on the centre. -/
structure SpectralChart (V E D' : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup D'] [InnerProductSpace ℝ D']
    (F : (Fin n → ℝ) → ℝ) (κ : ℝ → Y → Fin n → ℝ) (y : Y) where
  φ : D' → Y
  center : φ 0 = y
  covers : φ '' Metric.ball 0 (1/2) ∈ 𝓝 y
  continuous : ContinuousOn φ (Metric.closedBall 0 1)
  symbol : ℝ × D' → D' → ℝ
  trace : ℝ × D' → ℝ
  drift : ℝ × D' → D'
  csymbol : ContinuousOn (fun p : (ℝ × D') × D' => symbol p.1 p.2)
    ((Iio 0 ×ˢ Metric.closedBall 0 1) ×ˢ Metric.sphere 0 1)
  ctrace : ContinuousOn trace (Iio 0 ×ˢ Metric.closedBall 0 1)
  cdrift : ContinuousOn drift (Iio 0 ×ˢ Metric.closedBall 0 1)
  frames : ∀ τ < 0, ∀ z ∈ Metric.closedBall 0 1,
    ∃ P : SpectralCoordinates V E F (fun r => κ r ∘ φ) τ z,
      (fun d => ∑ i, P.a i * ⟪d,D (P.v i) P.β P.x⟫^2) = symbol (τ,z) ∧
      (∑ i, P.a i * ‖D (P.v i) P.β P.x‖^2) = trace (τ,z) ∧
      (∑ i, P.a i • D2 (P.v i) P.β P.x) = drift (τ,z)

def SpectralChart.toChart (A : SpectralChart V E D' F κ y)
    (hm : ∀ t < 0, ∀ y, IncreasingAt F (κ t y)) : Strict.Chart V E D' F κ y where
  φ := A.φ
  center := A.center
  covers := A.covers
  continuous := A.continuous
  symbol := A.symbol
  trace := A.trace
  drift := A.drift
  csymbol := A.csymbol
  ctrace := A.ctrace
  cdrift := A.cdrift
  frames := by
    intro τ hτ z hz
    obtain ⟨P,hP⟩ := A.frames _ hτ _ hz
    exact ⟨P.frameInChart (hm _ hτ _),hP⟩

end AncientSphere.Variation

namespace AncientSphere

open Pinching Variation

variable {V E X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
    {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → ℝ}

/-- Theorem 4.1. The sign of the curvature Hessian and the linearization
of the speed follow from its local spectral definition. -/
theorem theorem_4_1_spectral (hn : 2 ≤ n) {σ : ℝ}
    (H : NormalizedSpeed σ F) (hm : ∀ k, (∀ i, 0 < k i) → IncreasingAt F k)
    {k : ℝ → X → Fin n → ℝ} {h : ℝ → X → ℝ}
    (hk : ∀ t < 0, ∀ x i, 0 < k t x i) (hh : ∀ t < 0, ∀ x, 0 ≤ h t x)
    (hH : ∀ t < 0, ∀ x, h t x ≤ ∑ i, k t x i)
    (hdir : ∀ t < 0, ∀ x i, ∃ y, k t y = k t x ∧ h t y = k t x i)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : σ = -1 → ∀ t < 0, ∀ x, ∑ i, k t x i ≤ c * F (k t x))
    (hcont : ContinuousOn (fun p : ℝ × X => error σ F k h p.1 p.2) (Iio 0 ×ˢ Set.univ))
    (he : ∀ t < 0, ∀ x, (∀ y, error σ F k h t y ≤ error σ F k h t x) →
      Nonempty (SpectralJet V E F k h t x))
    {t : ℝ} (ht : t < 0) (lift : Y → X) {P N : Y → E}
    (hchart : PrincipalCharts P N (k t ∘ lift)) (hclosed : ClosedBoundary P N) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c ∈ Ico (0 : ℝ) 1,
      Set.range P = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c} :=
  theorem_4_1 (V := V) hn H hk hh hH hdir hc hb hcont
    (fun s hs x hx => ⟨(he s hs x hx).some.principal H (hk _ hs x) (hm _ (hk _ hs x))⟩)
    ht lift hchart hclosed


variable {D' : Type*} [NormedAddCommGroup D'] [InnerProductSpace ℝ D']
    [FiniteDimensional ℝ D'] [Nontrivial D']
    {κ : ℝ → Y → Fin n → ℝ} {P N : ℝ → Y → E} {r : ℝ → X → ℝ} {base : X → Y}

omit [TopologicalSpace X] [CompactSpace X] in
/-- Strict positivity in Remark 4.3 from the spectral representation.
The second derivative at the boundary is controlled by its values
at positive definite second fundamental forms. -/
theorem Strict.remark_4_3_spectral (hn : 2 ≤ n) (H : NormalizedSpeed 1 F)
    (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k)
    (hm : ∀ k, (∀ i, 0 ≤ k i) → IncreasingAt F k)
    (hk : ∀ t < 0, ∀ y i, 0 ≤ κ t y i)
    (hw : ContinuousOn (fun p : ℝ × Y => F (κ p.1 p.2)) (Iio 0 ×ˢ univ))
    (hchart : ∀ y, Nonempty (SpectralChart V E D' F κ y))
    (hneq : ∃ t < 0, PrincipalCharts (P t) (N t) (κ t) ∧ ClosedBoundary (P t) (N t) ∧
      ¬ ∃ e : E, ‖e‖ = 1 ∧ range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0})
    (hr : ∀ t < 0, ∀ x, 0 ≤ r t x)
    (hdir : ∀ t < 0, ∀ y i, ∃ x, base x = y ∧ r t x = κ t y i)
    (he : ∀ t < 0, ∀ x, r t x = 0 →
      Nonempty (SpectralJet V E F (fun τ => κ τ ∘ base) r t x)) :
    ∀ t < 0, ∀ y i, 0 < κ t y i := by
  have hcharts (y) : Nonempty (Strict.Chart V E D' F κ y) :=
    ⟨(hchart y).some.toChart (fun t ht z => hm _ (hk t ht z))⟩
  obtain ⟨A⟩ := Strict.scalar_equation H hc hk hw hcharts
  have hpos : ∃ s < 0, ∃ y, 0 < F (κ s y) := by
    obtain ⟨s,hs,hP,hN,hneq⟩ := hneq
    by_contra! h
    apply hneq
    apply Strict.equator_of_flat hn hP hN
    intro y i
    have hu := Finset.single_le_sum (f := κ s y)
      (fun j _ => hk _ hs y j) (Finset.mem_univ i)
    exact le_antisymm (hu.trans ((Strict.mean H hc (hk _ hs y)).trans (h s hs y))) (hk _ hs y i)
  intro t ht y i
  have hf := A.positive hpos ht y
  refine (hk t ht y i).lt_of_ne fun hz => ?_
  obtain ⟨x,rfl,hx⟩ := hdir t ht y i
  have h0 := hx.trans hz.symm
  exact (he _ ht _ h0).some.at_zero H hc ht (hk _ ht _) (hm _ (hk _ ht _)) hr hf h0

/-- Remark 4.3, including the classification once strict convexity follows. -/
theorem remark_4_3_spectral (hn : 2 ≤ n) (H : NormalizedSpeed 1 F)
    (hc : ∀ k, (∀ i, 0 ≤ k i) → ContinuousAt F k)
    (hm : ∀ k, (∀ i, 0 ≤ k i) → IncreasingAt F k)
    (hk : ∀ t < 0, ∀ y i, 0 ≤ κ t y i)
    (hw : ContinuousOn (fun p : ℝ × Y => F (κ p.1 p.2)) (Iio 0 ×ˢ univ))
    (hchart : ∀ y, Nonempty (SpectralChart V E D' F κ y))
    (hp : ∀ t < 0, PrincipalCharts (P t) (N t) (κ t))
    (hb : ∀ t < 0, ClosedBoundary (P t) (N t))
    (hbase : Continuous base)
    (hr : ∀ t < 0, ∀ x, 0 ≤ r t x)
    (hr' : ∀ t < 0, ∀ x, r t x ≤ ∑ i, κ t (base x) i)
    (hrc : ContinuousOn (fun p : ℝ × X => r p.1 p.2) (Iio 0 ×ˢ univ))
    (hdir : ∀ t < 0, ∀ y i, ∃ x, base x = y ∧ r t x = κ t y i)
    (he : ∀ t < 0, ∀ x, (∀ z, base z = base x → r t x ≤ r t z) →
      Nonempty (SpectralJet V E F (fun τ => κ τ ∘ base) r t x))
    {t : ℝ} (ht : t < 0) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ c ∈ Ico (0 : ℝ) 1,
      range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = c} := by
  by_cases heq : ∃ e : E, ‖e‖ = 1 ∧ range (P t) = {z : E | ‖z‖ = 1 ∧ ⟪z,e⟫ = 0}
  · obtain ⟨e,he,heq⟩ := heq
    exact ⟨e,he,0,⟨le_rfl,one_pos⟩,heq⟩
  have hpos := Strict.remark_4_3_spectral (P := P) (N := N) hn H hc hm hk hw hchart
    ⟨t,ht,hp _ ht,hb _ ht,heq⟩ hr hdir
    (fun s hs x hx => he _ hs x fun z _ => hx.le.trans (hr _ hs z))
  choose lift hl using fun y => (hdir _ ht y 0).imp fun _ h => h.1
  let k := fun s => κ s ∘ base
  have hK : k t ∘ lift = κ t := by ext y; simp [k,hl]
  have hdir' : ∀ s < 0, ∀ x i, ∃ z, k s z = k s x ∧ r s z = k s x i := by
    intro s hs x i
    obtain ⟨z,hz,hz'⟩ := hdir s hs (base x) i
    exact ⟨z,by simp [k,hz],hz'⟩
  have hF : ContinuousOn (fun p : ℝ × X => F (k p.1 p.2)) (Iio 0 ×ˢ univ) :=
    hw.comp ((continuous_fst.prodMk (hbase.comp continuous_snd)).continuousOn)
      fun _ h => ⟨h.1,mem_univ _⟩
  have hF' (s) (hs : s < 0) (x) : 0 < F (k s x) := H.positive _ (hpos _ hs _)
  have he' : ContinuousOn (fun p : ℝ × X => error 1 F k r p.1 p.2) (Iio 0 ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_const.sub (hrc.div hF fun p h => (hF' _ h.1 _).ne'))
  refine theorem_4_1_spectral (V := V) (E := E) hn H (fun k hk => hm k fun i => (hk i).le)
    (k := k) (fun s hs x => hpos _ hs (base x)) hr hr' hdir' (c := 0)
    le_rfl (by norm_num) he' ?_ ht lift (hK.symm ▸ hp _ ht) (hb _ ht)
  intro s hs x hmax
  apply he _ hs x
  intro z hz
  have hv := hmax z
  have heq' : k s z = k s x := by simp [k,hz]
  simp only [error,heq',one_mul,sub_le_sub_iff_left] at hv
  exact (div_le_div_iff_of_pos_right (hF' _ hs x)).mp hv

end AncientSphere

