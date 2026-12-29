module

public import AncientSphere.BundleEigen

/-!
# Normal curvature in a neighbourhood of an extremal direction
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace AncientSphere.Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace Y] {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ → Set E}
    {P N : ℝ → Y → E} {k : ℝ → Y → Fin n → ℝ} {t : ℝ} {z : D n} {y : Y}
    [FiniteDimensional ℝ E] [NeZero n] {A : Patch P N y n}


private theorem path {X : Type*} (p : ℝ → X → Prop) {x : X} (hx : p 0 x)
    (h : ∀ᶠ r in 𝓝 0, ∃ y, p r y) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ᶠ r in 𝓝 0, p r (γ r) := by
  classical
  refine ⟨fun r => if r = 0 then x else if hp : ∃ y, p r y then hp.choose else x,by simp,?_⟩
  filter_upwards [h] with r hr
  by_cases hz : r = 0
  · subst r
    simpa using hx
  simpa only [hz,↓reduceIte,dite_eq_left hr] using hr.choose_spec

theorem time_line (s t : ℝ) (n : ℕ) :
    (t,(0:D n)) + (s-t) • time n = (s,0) := by
  ext <;> simp [time]

omit [NeZero n] in
theorem space_line (s t : ℝ) (d : D n) :
    (t,(0:D n)) + s • spatial d = (t,s • d) := by
  ext <;> simp [spatial]

namespace Site

variable (S : Site F K k A t z)

omit [NeZero n] in
theorem timeK (s : ℝ) :
    S.Q.curv k ((t,0) + (s-t) • time n) = k s (A.p z) := by
  rw [time_line,Normal.curv,Normal.map,S.Q.center]

omit [NeZero n] in
theorem timeH (j : Fin n) : ∀ᶠ s in 𝓝 t, S.h j ((t,0) + (s-t) • time n) =
    curvature (jacobian P A.p s z) (jacobian N A.p s z) (S.B.u j) := by
  have hc : Continuous (fun s : ℝ => (s,(0:D n))) := by fun_prop
  filter_upwards [(hc.tendsto t).eventually S.near_coordinates] with s hs
  obtain ⟨hx,hm⟩ := hs.2.2.2.2 (S.B.u j)
  simp only [S.Q.derivative,S.Q.center,ContinuousLinearMap.id_apply] at hx hm
  rw [time_line,h,d,v,hm,hx]
  rfl

variable {m : ℕ} (C : Cover P N n m)

/-- The new direction can be represented in a second chart if the base
point leaves the closed coordinate ball of the initial chart. -/
theorem space (i j : Fin n) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ x, C.base x = S.Q.map ((t,0) + r • S.v i) ∧
      C.normal t x = S.h j ((t,0) + r • S.v i) := by
  have hc : Continuous (fun r : ℝ => (t,r • S.B.u i)) := by fun_prop
  have hh := hc.tendsto 0
  simp only [zero_smul] at hh
  filter_upwards [hh.eventually S.near_coordinates] with r hr
  obtain ⟨_,hz,_,hi,he⟩ := hr
  obtain ⟨B,_⟩ := A.principal S.f S.hJ S.ht hz
  obtain ⟨hx,hm⟩ := he (S.B.u j)
  have hw : fderiv ℝ S.Q.b (r • S.B.u i) (S.B.u j) ≠ 0 := by
    intro heq
    have hv := hi.inverse_apply_self (S.B.u j)
    rw [heq,map_zero] at hv
    exact S.B.nonzero j hv.symm
  rw [v,space_line]
  unfold h d v
  rw [hx,hm]
  exact C.represents S.f S.hJ S.ht B hw
end Site

namespace Cover

variable {m : ℕ} (C : Cover P N n m)

/-- At a fiber extremum we choose an orthonormal principal frame which
contains the given direction, and vary it in normal coordinates. -/
theorem jet (f : Family F K P N k) (hJ : Round.times (diag F) = Iio 0)
    (ht : t < 0) (x : Dir n m) {σ : ℝ} (hs : σ ≠ 0)
    (hm : ∀ b, C.base b = C.base x → σ * C.normal t x ≤ σ * C.normal t b) :
    ∃ R : TraceExtension.Jet (V n) E F (fun s => k s ∘ C.base) C.normal t x,
      Variation.Smooth (F ∘ R.K) R.x ∧
      ∀ᶠ u in 𝓝 R.x, ∃ s < 0, ∃ b, R.K u = k s b := by
  let A := C.patch x.1
  let z := x.2.1.val
  let w := x.2.2.val
  have hz : z ∈ Metric.ball 0 2 := ball_large x.2.1.property
  obtain ⟨B,hB⟩ := A.principal f hJ ht hz
  obtain ⟨B',j,c,hc,hj⟩ := B.adapt (dir_ne_zero x) hs (fun i => by
    obtain ⟨b,hb,hb'⟩ := C.principal f hJ ht (C.base x) i
    exact (hm b hb).trans_eq (congrArg (σ * ·) hb'))
  obtain ⟨Q⟩ := A.coordinates f hJ ht hz
  let S : Site F K k A t z := ⟨f,hJ,ht,hz,Q,B'⟩
  have htime : (fun s => C.normal s x) =ᶠ[𝓝 t] fun s => S.h j ((t,0) + (s-t) • time n) := by
    filter_upwards [S.timeH j] with s he
    rw [he,show S.B.u j = c • w from hj,curvature_smul hc.ne']
    rfl
  have hc' : C.normal t x = S.h j (t,0) := by simpa using htime.self_of_nhds
  have hb : C.base x = S.Q.map (t,0) := by rw [Normal.map,S.Q.center]; rfl
  have hγ (i) : ∃ γ : ℝ → Dir n m, γ 0 = x ∧ ∀ᶠ r : ℝ in 𝓝 0,
      C.base (γ r) = S.Q.map ((t,0) + r • S.v i) ∧
      C.normal t (γ r) = S.h j ((t,0) + r • S.v i) :=
    path _ (by simpa using And.intro hb hc') (S.space C i j)
  choose γ hcenter hγ' using hγ
  let R : TraceExtension.Jet (V n) E F (fun s => k s ∘ C.base) C.normal t x :=
    { toData := S.toData
      j := j
      γ := γ
      center := hcenter
      timeH := htime
      timeK := Eventually.of_forall fun s => (S.timeK s).symm
      spaceH := fun i => (hγ' i).mono fun _ h => h.2
      spaceK := fun i => (hγ' i).mono fun r h => by
        change k t (C.base (γ i r)) = S.Q.curv k ((t,0) + r • S.v i)
        rw [h.1,Normal.curv]
        simp only [Site.v,space_line] }
  refine ⟨R,S.smooth_speed,?_⟩
  exact S.near_coordinates.mono fun u h => ⟨u.1,h.1,S.Q.map u,rfl⟩

end Cover
end AncientSphere.Bundle
