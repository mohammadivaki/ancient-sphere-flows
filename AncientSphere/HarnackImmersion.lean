import AncientSphere.HarnackPast
import AncientSphere.PrincipalData

/-!
# Principal curvatures of an ancient immersion in the sphere

Start with the position and outward unit normal on the parameter manifold.
The second fundamental form is positive definite. The ordinary material
charts give the principal curvatures and principal vectors by the spectral
theorem. The chart differential carries these vectors into the tangent
spaces used by the Harnack estimate.
-/

open TauCeti TauCeti.Manifold HarnackFlows Function Set Topology Filter VectorField
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace AncientSphere.Harnack

open AncientSphere.Bundle

variable {n : ℕ} (M : Type*) [TopologicalSpace M] [ChartedSpace (D n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,D n) ∞ M]
  (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "I" => 𝓘(ℝ,D n)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ,D n) 𝓘(ℝ)

/-- The positive definiteness of ⟪dν,dX⟫ already implies that the
spatial differential of X is injective. -/
structure StrictImmersion where
  dimension : Module.finrank ℝ V = n + 2
  X : M × ℝ → V
  ν : M × ℝ → V
  smooth : ∀ q : M × ℝ, q.2 < 0 → ContMDiffAt J 𝓘(ℝ,V) ∞ X q
  normal_smooth : ∀ q : M × ℝ, q.2 < 0 → ContMDiffAt J 𝓘(ℝ,V) ∞ ν q
  position : ∀ q : M × ℝ, q.2 < 0 → ‖X q‖ = 1
  unit : ∀ q : M × ℝ, q.2 < 0 → ‖ν q‖ = 1
  orthogonal : ∀ q : M × ℝ, q.2 < 0 → ⟪ν q,X q⟫ = 0
  normal : ∀ q : M × ℝ, q.2 < 0 → ∀ v : TangentSpace I q.1,
    ⟪QuadricMotion.spatial I X q v,ν q⟫ = 0
  strict : ∀ q : M × ℝ, q.2 < 0 → ∀ v : TangentSpace I q.1, v ≠ 0 →
    0 < ⟪QuadricMotion.spatial I ν q v,QuadricMotion.spatial I X q v⟫

namespace StrictImmersion

variable {M V} (S : StrictImmersion (n := n) M V)

/-- The material convention uses the inward normal. -/
def P (t : ℝ) (y : M) := S.X (y,t)
def N (t : ℝ) (y : M) := -S.ν (y,t)

section
omit [T2Space M] [FiniteDimensional ℝ V]

private theorem centered_chart (y : M) :
    ∃ p : OpenPartialHomeomorph (D n) M, 0 ∈ p.source ∧ p 0 = y ∧
      ∀ z ∈ p.source, ContMDiffAt I I ∞ p z ∧ Function.Injective (mfderiv I I p z) := by
  let c := chartAt (D n) y
  let a := c y
  let p := (Homeomorph.addRight a).toOpenPartialHomeomorph.trans c.symm
  have hc : y ∈ c.source := mem_chart_source (D n) y
  have hs : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
  have hf : ContMDiffOn I I ∞ c c.source := contMDiffOn_chart
  have h₀ : 0 ∈ p.source := by
    refine ⟨mem_univ _,?_⟩
    change 0 + a ∈ c.target
    rw [zero_add]
    exact c.map_source hc
  have hy : p 0 = y := by
    change c.symm (0+a) = y
    rw [zero_add]
    exact c.left_inv hc
  refine ⟨p,h₀,hy,?_⟩
  intro z hz
  have hza : z+a ∈ c.target := hz.2
  have hp : ContMDiffAt I I ∞ p z :=
    by
      have ha : ContMDiffAt I I ∞ (fun w : D n => w + a) z :=
        contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
      have hb := (hs.contMDiffAt (c.open_target.mem_nhds hza)).comp (f := fun w : D n => w + a) z ha
      exact hb
  have hd : MDifferentiableAt I I p z := hp.mdifferentiableAt (by simp)
  have he : MDifferentiableAt I I c (p z) :=
    (hf.contMDiffAt (c.open_source.mem_nhds (c.map_target hza))).mdifferentiableAt (by simp)
  have hh : c ∘ p =ᶠ[𝓝 z] (fun w => w + a) :=
    (p.open_source.eventually_mem hz).mono fun w hw => c.right_inv hw.2
  have hder (v : TangentSpace I z) :
      mvfderiv I c (p z) (mfderiv I I p z v) = (v : D n) := by
    rw [← mvfderiv_comp_apply z he hd,hh.mvfderiv_eq,mvfderiv_eq_fderiv]
    simp [fderiv_add_const]
    rfl
  exact ⟨hp,fun u v huv => (hder u).symm.trans ((congrArg _ huv).trans (hder v))⟩

omit [IsManifold I ∞ M] in
private theorem d_chart {p : D n → M} {z : D n} {t : ℝ} {Y : M × ℝ → V}
    (hy : ContMDiffAt J 𝓘(ℝ,V) ∞ Y (p z,t)) (hp : ContMDiffAt I I ∞ p z) (v : D n) :
    fderiv ℝ (fun w => Y (p w,t)) z v =
      QuadricMotion.spatial I Y (p z,t) (mfderiv I I p z v) := by
  have h := hy.mdifferentiableAt (by simp)
  have he : MDifferentiableAt I 𝓘(ℝ,V) (fun w => Y (w,t)) (p z) :=
    (hy.comp (p z) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hd := mvfderiv_comp_apply z he (hp.mdifferentiableAt (by simp)) v
  rw [mvfderiv_eq_fderiv] at hd
  refine hd.trans ?_
  exact (h.mvfderiv_prod_eq_apply_of_snd_eq_zero (v := (mfderiv I I p z v,(0:ℝ))) rfl).symm

omit [IsManifold I ∞ M] in
private theorem pull_smooth {p : D n → M} {z : D n} {t : ℝ} {Y : M × ℝ → V}
    (hy : ContMDiffAt J 𝓘(ℝ,V) ∞ Y (p z,t)) (hp : ContMDiffAt I I ∞ p z) :
    ContDiffAt ℝ ∞ (fun w : ℝ × D n => Y (p w.2,w.1)) (t,z) := by
  apply contMDiffAt_iff_contDiffAt.mp
  have hs : ContMDiffAt 𝓘(ℝ,ℝ × D n) I ∞ Prod.snd (t,z) :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  have hf : ContMDiffAt 𝓘(ℝ,ℝ × D n) 𝓘(ℝ) ∞ Prod.fst (t,z) :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  exact hy.comp (t,z) ((hp.comp (t,z) hs).prodMk hf)

omit [IsManifold I ∞ M] in
theorem injective (q : M×ℝ) (hq : q.2 < 0) :
    Function.Injective (QuadricMotion.spatial I S.X q) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u hu
  by_contra hn
  have h := S.strict q hq u hn
  rw [hu,inner_zero_right] at h
  exact (lt_irrefl _ h)

omit [IsManifold I ∞ M] in
theorem jac_X {p : D n → M} {t : ℝ} {z : D n} (ht : t < 0) (hp : ContMDiffAt I I ∞ p z)
    (v : D n) : jacobian S.P p t z v =
      QuadricMotion.spatial I S.X (p z,t) (mfderiv I I p z v) :=
  d_chart (S.smooth _ ht) hp v

omit [IsManifold I ∞ M] in
theorem jac_N {p : D n → M} {t : ℝ} {z : D n} (ht : t < 0) (hp : ContMDiffAt I I ∞ p z)
    (v : D n) : jacobian S.N p t z v =
      -(QuadricMotion.spatial I S.ν (p z,t) (mfderiv I I p z v)) := by
  change fderiv ℝ (-(fun w => S.ν (p w,t))) z v = _
  rw [fderiv_neg]
  exact congrArg Neg.neg (d_chart (S.normal_smooth _ ht) hp v)

theorem chart (y : M) :
    ∃ A : LocalChart (Iio (0:ℝ)) S.P S.N y n, ContMDiffAt I I ∞ A.p 0 := by
  obtain ⟨p,h0,hc,hs⟩ := centered_chart (n:=n) y
  refine ⟨⟨p,h0,hc,?_,?_,?_,?_⟩,(hs _ h0).1⟩
  · rintro ⟨t,z⟩ h
    exact (pull_smooth (S.smooth (p z,t) h.1) (hs z h.2).1).contDiffWithinAt
  · rintro ⟨t,z⟩ h
    exact (pull_smooth (S.normal_smooth (p z,t) h.1) (hs z h.2).1).neg.contDiffWithinAt
  · intro t ht z hz v w he
    rw [S.jac_X ht (hs z hz).1, S.jac_X ht (hs z hz).1] at he
    exact (hs z hz).2 (S.injective (p z,t) ht he)
  · intro t ht z hz w
    rw [S.jac_X ht (hs z hz).1, N, inner_neg_left, real_inner_comm, S.normal (p z,t) ht _, neg_zero]

theorem charts (y : M) : Nonempty (LocalChart (Iio (0:ℝ)) S.P S.N y n) :=
  ⟨(S.chart y).choose⟩

end

variable [NeZero n]

section
omit [T2Space M]

theorem data :
    ∃ k : ℝ → M → Fin n → ℝ, (∀ t < 0, ∀ x, LocalChart.Indexed (S.P t) (S.N t) x (k t x)) ∧
      (∀ t < 0, ∀ x, Monotone (k t x)) ∧
        ContinuousOn (Function.uncurry k) (Iio (0:ℝ) ×ˢ univ) := by
  refine LocalChart.ordered_data S.dimension isOpen_Iio S.charts
    (fun t ht y => S.position (y,t) ht) (fun t ht y => ?_) (fun t ht y => ?_)
  · rw [N,norm_neg,S.unit (y,t) ht]
  · rw [P,N,inner_neg_right,real_inner_comm,S.orthogonal (y,t) ht,neg_zero]

/-- The eigenvalues are ordered, with repetitions. -/
def k := S.data.choose

theorem coordinates : PrincipalCoordinates (Iio (0:ℝ)) S.P S.N S.k := by
  intro t ht x
  obtain ⟨ψ,U,_,h⟩ := S.data.choose_spec.1 t ht x
  exact ⟨ψ,U,h⟩

theorem ordered (t : ℝ) (ht : t < 0) (x : M) : Monotone (S.k t x) :=
  S.data.choose_spec.2.1 t ht x

theorem continuous_k : ContinuousOn (Function.uncurry S.k) (Iio (0:ℝ) ×ˢ univ) :=
  S.data.choose_spec.2.2

/-- The basis is orthonormal for the induced metric. It is constructed at
one point, without making a smooth choice as the eigenvalues vary. -/
theorem frame (t : ℝ) (ht : t < 0) (y : M) :
    ∃ e : Module.Basis (Fin n) ℝ (TangentSpace I y),
      (∀ i j, ⟪QuadricMotion.spatial I S.X (y,t) (e i),
        QuadricMotion.spatial I S.X (y,t) (e j)⟫ = if i = j then 1 else 0) ∧
      ∀ i, QuadricMotion.spatial I S.ν (y,t) (e i) =
        S.k t y i • QuadricMotion.spatial I S.X (y,t) (e i) := by
  obtain ⟨A,hA⟩ := S.chart y
  obtain ⟨B⟩ := A.indexed_frame isOpen_Iio (t := t) ht A.zero
    (fun x => S.position (x,t) ht) (S.data.choose_spec.1 t ht (A.p 0))
  rw [← A.center]
  let dX := QuadricMotion.spatial I S.X (A.p 0,t)
  let u := fun i : Fin n => mfderiv I I A.p 0 (B.u i)
  have hdx : dX ∘ u = jacobian S.P A.p t 0 ∘ B.u :=
    funext fun i => (S.jac_X ht hA (B.u i)).symm
  have hu : Orthonormal ℝ (dX ∘ u) := hdx.symm ▸ B.ortho
  let e := basisOfLinearIndependentOfCardEqFinrank (hu.linearIndependent.of_comp dX.toLinearMap)
    (by change Fintype.card (Fin n) = Module.finrank ℝ (D n); simp [D])
  have heq : ⇑e = u := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨e,?_⟩
  rw [heq]
  refine ⟨orthonormal_iff_ite.mp hu,?_⟩
  intro i
  have he := B.eigen i
  rw [S.jac_N ht hA,S.jac_X ht hA,neg_smul] at he
  exact neg_injective he

theorem positive (t : ℝ) (ht : t < 0) (y : M) : S.k t y ∈ posCone n := by
  obtain ⟨e,ho,hw⟩ := S.frame t ht y
  intro i
  have hh := S.strict (y,t) ht (e i) (e.ne_zero i)
  rw [hw,real_inner_smul_left,ho i i,ite_eq_left rfl,mul_one] at hh
  exact hh

end

/-- Equation (1.1) using the eigenvalues of the given immersion. -/
def Evolves (F : PrincipalSpeed n) : Prop :=
  ∀ q : M × ℝ, q.2 < 0 →
    mvfderiv J S.X q (dtField I q) = (-F.Φ (S.k q.2 q.1)) • S.ν q

def flow (F : PrincipalSpeed n) (h : S.Evolves F) : SphereFlow I M V F where
  dimension := by simp [D]
  ambient := S.dimension
  X := S.X
  ν := S.ν
  κ := fun q => S.k q.2 q.1
  smooth := S.smooth
  normal_smooth := S.normal_smooth
  position := S.position
  unit := S.unit
  orthogonal := S.orthogonal
  normal := S.normal
  strict := fun q hq => S.positive _ hq _
  principal := fun q hq => S.frame _ hq _
  equation := h

variable {F : PrincipalSpeed n}

omit [T2Space M] in
theorem velocity_iff : S.Evolves F ↔ ∀ t < 0, ∀ y : M,
    HasDerivAt (fun s => S.P s y) (F.Φ (S.k t y) • S.N t y) t := by
  have he (t : ℝ) (ht : t < 0) (y : M) :
      HasDerivAt (fun s => S.P s y) (mvfderiv J S.X (y,t) (dtField I (y,t))) t := by
    have hc : ContDiffAt ℝ ∞ (fun s => S.P s y) t :=
      contMDiffAt_iff_contDiffAt.mp
        ((S.smooth (y,t) ht).comp t (contMDiffAt_const.prodMk contMDiffAt_id))
    have hd := ((S.smooth (y,t) ht).mdifferentiableAt
      (by simp)).mvfderiv_prod_eq_apply_of_fst_eq_zero (v := dtField I (y,t)) rfl
    have hd' : mvfderiv J S.X (y,t) (dtField I (y,t)) =
        deriv (fun s => S.P s y) t :=
      hd.trans (mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (fun s => S.P s y) t (1:ℝ))
    rw [hd']
    exact (hc.differentiableAt (by simp)).hasDerivAt
  constructor
  · intro h t ht y
    simpa only [h (y,t) ht, N, smul_neg, neg_smul] using he t ht y
  · rintro h ⟨y,t⟩ ht
    simpa only [N, smul_neg, neg_smul] using (he t ht y).unique (h t ht y)

variable [CompactSpace M] [Nonempty M]

/-- Proposition 3.4 for a strictly convex ancient immersion. -/
theorem proposition_3_4 (h : S.Evolves F) (hF : ConvexOn ℝ (posCone n) F.Φ) :
    (∀ y : M, ∀ t < 0, 0 ≤ deriv (fun s => F.Φ (S.k s y)) t -
      (S.flow F h).gradientTerm y t) ∧
    ∀ t₀ : ℝ, 0 < t₀ → ∃ z : M, ∀ y : M, ∀ t ≤ -t₀,
      (∑ i, S.k t y i) ≤ (n : ℝ) / F.Φ 1 * F.Φ (S.k (-t₀) z) :=
  (S.flow F h).proposition_3_4 hF

theorem boundedPast (h : S.Evolves F) (hs : Speed F.Φ)
    (hF : ConvexOn ℝ (posCone n) F.Φ) : BoundedPast F.Φ S.k :=
  (S.flow F h).boundedPast hs hF

end StrictImmersion
end AncientSphere.Harnack
