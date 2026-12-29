module

public import AncientSphere.BundlePrincipal

/-!
# Constant changes of time in material coordinates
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


open TimeChange

variable {a : ℝ}

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

def dilation (a : ℝ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ℝ × G →L[ℝ] ℝ × G :=
  (a • ContinuousLinearMap.fst ℝ ℝ G).prod (ContinuousLinearMap.snd ℝ ℝ G)

theorem dilation_normal (a : ℝ) (v : G) : dilation a G (0,v) = (0,v) := by
  simp [dilation]

end

omit [NeZero n] [FiniteDimensional ℝ E] [TopologicalSpace Y] in
theorem scaled_defining (h : DefinedAt P N (a*t) y) :
    DefinedAt (atTime a P) (atTime a N) t y := by
  obtain ⟨H,hs,hh,hd⟩ := h
  let L := dilation a E
  let b := (t,P (a*t) y)
  have he : L b = (a*t,P (a*t) y) := rfl
  have hc : ContDiffAt ℝ ∞ H (L b) := he.symm ▸ hs
  have hl := L.continuous.tendsto b
  rw [he] at hl
  refine ⟨H ∘ L,hc.comp b L.contDiff.contDiffAt,hl.eventually hh,?_⟩
  intro v
  change fderiv ℝ (H ∘ L) b (0,v) = ⟪v,N (a*t) y⟫
  rw [fderiv_comp _ (hc.differentiableAt (by simp)) L.differentiableAt,L.fderiv,he,
    ContinuousLinearMap.comp_apply,show L (0,v) = (0,v) from dilation_normal a v]
  exact hd v

def Patch.scaled (A : Patch P N y n) (ha : 0 < a) :
    Patch (atTime a P) (atTime a N) y n where
  p := A.p
  center := A.center
  covers := A.covers
  continuous := A.continuous
  position := A.position.comp (dilation a (D n)).contDiff.contDiffOn
    (fun _ h => ⟨mul_neg_of_pos_of_neg ha h.1,h.2⟩)
  normal := A.normal.comp (dilation a (D n)).contDiff.contDiffOn
    (fun _ h => ⟨mul_neg_of_pos_of_neg ha h.1,h.2⟩)
  projection := fun _ h => A.projection _ (mul_neg_of_pos_of_neg ha h)

omit [NeZero n] in
theorem scaled_speed (hF : Speed F) (ha : 0 < a) : Speed (speed a F) where
  symmetric k e := by rw [speed,speed,hF.symmetric]
  zero := by simp [speed,hF.zero]
  pos _ h := mul_pos ha (hF.pos _ h)
  mono := fun _ hx _ hy h => mul_le_mul_of_nonneg_left (hF.mono hx hy h) ha.le
  cont := continuousOn_const.mul hF.cont
  smooth := contDiffOn_const.mul hF.smooth

omit [FiniteDimensional ℝ E] [NeZero n] in
theorem Family.scaled (f : Family F K P N k) (ha : 0 < a)
    (hJ : Round.times (diag F) = Iio 0)
    (hJ' : Round.times (diag (speed a F)) = Iio 0) :
    Family (speed a F) (atTime a K) (atTime a P) (atTime a N) (atTime a k) := by
  have neg (s : ℝ) (h : s ∈ Round.times (diag (speed a F))) :
      a*s ∈ Round.times (diag F) := by
    rw [hJ'] at h
    rw [hJ]
    exact mul_neg_of_pos_of_neg ha h
  let L := fun p : ℝ × Y => (a*p.1,p.2)
  have hL : Continuous L := by unfold L; fun_prop
  have hs : MapsTo L (Round.times (diag (speed a F)) ×ˢ univ)
      (Round.times (diag F) ×ˢ univ) := fun _ h => ⟨neg _ h.1,h.2⟩
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => a*r) a s := by
    simpa using (hasDerivAt_id' s).const_mul a
  exact {
    position := f.position.comp hL.continuousOn hs
    normal := f.normal.comp hL.continuousOn hs
    normal_time := fun _ h b => (f.normal_time _ (neg _ h) b).comp _ (hd _).differentiableAt
    sphere := fun _ h => f.sphere _ (neg _ h)
    unit := fun _ h => f.unit _ (neg _ h)
    tangent := fun _ h => f.tangent _ (neg _ h)
    body := fun _ h => f.body _ (neg _ h)
    covers := fun _ h => f.covers _ (neg _ h)
    convex := fun _ h => f.convex _ (neg _ h)
    injective := fun _ h => f.injective _ (neg _ h)
    defining := fun _ h b => scaled_defining (f.defining _ (neg _ h) b)
    ordered := fun _ h => f.ordered _ (neg _ h)
    kc := f.kc.comp hL.continuousOn hs
    charts := fun _ h => f.charts _ (neg _ h)
    motion := fun s h b => by
      simpa only [atTime,speed,mul_smul,Function.comp_def] using
        (f.motion _ (neg _ h) b).scomp s (hd s)
    patches := fun b => ⟨(f.patches b).some.scaled ha⟩ }

end AncientSphere.Bundle
