module

public import AncientSphere.BundleNormal

/-!
# The Gauss and Weingarten equations in the chosen coordinates

The second derivatives of the immersion are computed by differentiating
the tangency identities. The tangential component vanishes by construction
of the coordinate system.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}
    [FiniteDimensional ℝ E] {A : Patch P N y n}

/-- Fix a time, a point, and principal directions in a material patch. -/
structure Site (F : (Fin n → ℝ) → ℝ) (K : ℝ → Set E) (k : ℝ → Y → Fin n → ℝ)
    (A : Patch P N y n) (t : ℝ) (z : D n) where
  f : Family F K P N k
  hJ : Round.times (diag F) = Iio 0
  ht : t < 0
  hz : z ∈ Metric.ball 0 2
  Q : Normal A t z
  B : Frame (jacobian P A.p t z) (jacobian N A.p t z) (k t (A.p z))

namespace Site

open Variation (Smooth D2 d_inner D_congr)

variable (S : Site F K k A t z)

def v (i : Fin n) := spatial (S.B.u i)
def d (i : Fin n) := Variation.D (S.v i) S.Q.X
def h (i : Fin n) (a : V n) := -⟪Variation.D (S.v i) S.Q.M a,S.d i a⟫ / ‖S.d i a‖^2

theorem smoothX : Smooth S.Q.X (t,0) := S.Q.smoothX S.ht S.hz
theorem smoothN : Smooth S.Q.M (t,0) := S.Q.smoothM S.ht S.hz

theorem position : S.Q.X (t,0) = P t (A.p z) := by
  simp [Normal.X,pull,S.Q.center]
theorem normal : S.Q.M (t,0) = N t (A.p z) := by
  simp [Normal.M,pull,S.Q.center]
theorem derivative (i : Fin n) : S.d i (t,0) = jacobian P A.p t z (S.B.u i) :=
  S.Q.spatial_X S.ht S.hz _

theorem ortho (i j : Fin n) :
    ⟪S.d i (t,0),S.d j (t,0)⟫ = if i = j then 1 else 0 := by
  rw [S.derivative,S.derivative]
  by_cases h : i = j
  · subst j
    simp [S.B.unit]
  simp only [h,↓reduceIte]
  exact S.B.ortho.2 h

theorem weingarten (i : Fin n) :
    Variation.D (S.v i) S.Q.M (t,0) = -k t (A.p z) i • S.d i (t,0) := by
  rw [S.derivative,v,S.Q.spatial_N S.ht S.hz,S.B.eigen]

theorem near : ∀ᶠ u in 𝓝 (t,(0:D n)), u.1 ∈ Round.times (diag F) ∧
    ContDiffAt ℝ ∞ S.Q.X u ∧ ContDiffAt ℝ ∞ S.Q.M u := by
  filter_upwards [S.smoothX,S.smoothN,(continuous_fst.tendsto (t,(0:D n))).eventually
    (gt_mem_nhds S.ht)] with u hX hM hu
  exact ⟨by rwa [S.hJ],hX,hM⟩

theorem sphere : ∀ᶠ u in 𝓝 (t,(0:D n)), ⟪S.Q.X u,S.Q.X u⟫ = 1 :=
  S.near.mono fun _ hu => inner_self_one (S.f.sphere _ hu.1 _)

theorem unit : ∀ᶠ u in 𝓝 (t,(0:D n)), ⟪S.Q.M u,S.Q.M u⟫ = 1 :=
  S.near.mono fun _ hu => inner_self_one (S.f.unit _ hu.1 _)

theorem radial : ∀ᶠ u in 𝓝 (t,(0:D n)), ⟪S.Q.M u,S.Q.X u⟫ = 0 :=
  S.near.mono fun _ hu => (real_inner_comm _ _).trans (S.f.tangent _ hu.1 _)

omit [FiniteDimensional ℝ E] in
private theorem line {u : V n} {q : V n → E} {r : ℝ} (v : V n) (h : DifferentiableAt ℝ q u) :
    HasDerivAt (fun s : ℝ => q (u + (s-r) • v)) (Variation.D v q u) r := by
  let l := fun s : ℝ => u + (s-r) • v
  have hl : HasDerivAt l v r := by
    simpa [l] using (((hasDerivAt_id' r).sub_const r).smul_const v).const_add u
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq _ hl (by simp)

theorem velocity : ∀ᶠ u in 𝓝 (t,(0:D n)), Variation.D (time n) S.Q.X u =
    F (S.Q.curv k u) • S.Q.M u := by
  filter_upwards [S.near] with u hu
  exact (line (r := u.1) (time n)
    (hu.2.1.differentiableAt (by simp))).unique
    ((S.f.motion _ hu.1 (S.Q.map u)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [Normal.X,pull,time,Normal.map]))

theorem tangent (i : Fin n) : ∀ᶠ u in 𝓝 (t,(0:D n)),
    ⟪S.Q.X u,S.d i u⟫ = 0 ∧ ⟪S.Q.M u,S.d i u⟫ = 0 := by
  filter_upwards [S.near] with u hu
  have hd := line (r := 0) (S.v i) (hu.2.1.differentiableAt (by simp))
  let g := fun s : ℝ => S.Q.X (u + (s-0) • S.v i)
  have he : g 0 = S.Q.X u := by simp [g]
  have hg (s) : g s = P u.1 (S.Q.map (u + (s-0) • S.v i)) := by
    simp [g,v,spatial,Normal.X,Normal.map,pull]
  have hg' : HasDerivAt g (S.d i u) 0 := hd
  constructor
  · have hh : HasDerivAt (fun s => ⟪g s,g s⟫) 0 0 := by
      refine (hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [hg]
      exact inner_self_one (S.f.sphere _ hu.1 _)
    have h := (hg'.inner ℝ hg').unique hh
    rw [he,real_inner_comm (S.Q.X u)] at h
    linarith
  · have hmin : IsLocalMin (fun s => ⟪g s,S.Q.M u⟫) 0 := by
      apply Eventually.of_forall
      intro s
      dsimp only
      rw [he,hg,show ⟪S.Q.X u,S.Q.M u⟫ = 0 from S.f.tangent _ hu.1 (S.Q.map u)]
      have b := S.f.body _ hu.1
      exact (b.supports _ ⟨S.Q.map u,rfl⟩).2 _ (b.boundary _ ⟨_,rfl⟩)
    have h := hmin.hasDerivAt_eq_zero (hg'.inner ℝ (hasDerivAt_const _ (S.Q.M u)))
    rw [inner_zero_right,zero_add] at h
    exact (real_inner_comm _ _).trans h

theorem d_normal (i j : Fin n) : ∀ᶠ u in 𝓝 (t,(0:D n)),
    ⟪S.Q.M u,Variation.D (S.v i) (S.d j) u⟫ =
      -⟪Variation.D (S.v i) S.Q.M u,S.d j u⟫ := by
  have he : (fun u => ⟪S.Q.M u,S.d j u⟫) =ᶠ[𝓝 (t,(0:D n))] fun _ => 0 :=
    (S.tangent j).mono fun _ hz => hz.2
  filter_upwards [he.eventuallyEq_nhds,S.smoothN,S.smoothX.d (S.v j)] with u hu hM hX
  have h := D_congr (S.v i) hu
  rw [d_inner (g := S.d j) _ (hM.differentiableAt (by simp)) (hX.differentiableAt (by simp))] at h
  have h0 : Variation.D (S.v i) (fun _ : V n => (0:ℝ)) u = 0 := by simp [Variation.D]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h

theorem d_radial (i j : Fin n) :
    ⟪S.Q.X (t,0),Variation.D (S.v i) (S.d j) (t,0)⟫ = -⟪S.d i (t,0),S.d j (t,0)⟫ := by
  have h := D_congr (S.v i) (show (fun u => ⟪S.Q.X u,S.d j u⟫)
      =ᶠ[𝓝 (t,(0:D n))] fun _ => 0 from (S.tangent j).mono fun _ hz => hz.1)
  rw [d_inner (g := S.d j) _ S.smoothX.diff (S.smoothX.d (S.v j)).diff] at h
  have h0 : Variation.D (S.v i) (fun _ : V n => (0:ℝ)) (t,0) = 0 := by simp [Variation.D]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h


include S in
theorem gauss [NeZero n] (i j : Fin n) :
    Variation.D (S.v j) (Variation.D (S.v i) S.Q.X) (t,0) =
      if i = j then -S.Q.X (t,0) + k t (A.p z) i • S.Q.M (t,0) else 0 := by
  let W := Variation.D (S.v j) (S.d i) (t,0)
  let R := if i = j then -S.Q.X (t,0) + k t (A.p z) i • S.Q.M (t,0) else 0
  have hn := (S.d_normal j i).self_of_nhds
  have hr := S.d_radial j i
  rw [S.weingarten,real_inner_smul_left,S.ortho] at hn
  rw [S.ortho] at hr
  have hp : ⟪S.Q.X (t,0),W-R⟫ = 0 ∧ ⟪S.Q.M (t,0),W-R⟫ = 0 := by
    have hh := S.radial.self_of_nhds
    have h' := (real_inner_comm _ _).trans hh
    simp only [W,R,inner_sub_right,hn,hr]
    by_cases h : i = j
    · subst j
      simp only [ite_true,inner_add_right,inner_neg_right,real_inner_smul_right,
        S.sphere.self_of_nhds,S.unit.self_of_nhds,hh,h']
      constructor <;> ring
    simp [h,Ne.symm h]
  obtain ⟨B,hB⟩ := A.principal S.f S.hJ S.ht S.hz
  rw [S.position,S.normal] at hp
  have he := hB.expand _ hp.1 hp.2
  have h0 (a) : ⟪W-R,jacobian P A.p t z (B.u a)⟫ = 0 := by
    have h := proj_orthogonal B.injective
      (S.Q.projection_zero S.ht S.hz (S.B.u j) (S.B.u i)) (B.u a)
    rw [inner_sub_left,show ⟪W,jacobian P A.p t z (B.u a)⟫ = 0 from h]
    unfold R
    rw [S.position,S.normal]
    split
    · rw [inner_add_left,inner_neg_left,real_inner_smul_left]
      exact by rw [show ⟪P t (A.p z),jacobian P A.p t z (B.u a)⟫ = 0 from hB.radial _,
        show ⟪N t (A.p z),jacobian P A.p t z (B.u a)⟫ = 0 from hB.normal _]; ring
    simp
  change W = R
  apply sub_eq_zero.mp
  simpa only [Function.comp_apply,h0,zero_smul,Finset.sum_const_zero] using he

theorem nonzero (i : Fin n) : ∀ᶠ u in 𝓝 (t,(0:D n)), S.d i u ≠ 0 := by
  have hd : ContinuousAt (S.d i) (t,0) := (S.smoothX.d (S.v i)).diff.continuousAt
  apply hd.eventually_ne
  rw [S.derivative]
  exact norm_ne_zero_iff.mp (by rw [S.B.unit]; exact one_ne_zero)

theorem smoothH (i : Fin n) : Smooth (S.h i) (t,0) := by
  filter_upwards [S.nonzero i,S.smoothX.d (S.v i),S.smoothN.d (S.v i)] with u hne hx hn
  have hh : ContDiffAt ℝ ∞ (fun w => ‖S.d i w‖^2) u := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact hx.inner ℝ hx
  exact (hn.inner ℝ hx).neg.div hh (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

theorem rayleigh (i : Fin n) : ∀ᶠ u in 𝓝 (t,(0:D n)),
    ⟪S.Q.M u,D2 (S.v i) S.Q.X u⟫ = S.h i u * ⟪S.d i u,S.d i u⟫ := by
  filter_upwards [S.nonzero i,S.d_normal i i] with u hu hh
  rw [real_inner_self_eq_norm_sq,h,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
  exact hh

end Site
end AncientSphere.Bundle

