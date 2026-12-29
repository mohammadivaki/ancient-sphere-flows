module

public import AncientSphere.SpatialJet
public import AncientSphere.MetricRoot
public import AncientSphere.OperatorTrace

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Graph
open Real
variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {a b d B t y z : ℝ} {e x : E}
  {u : Solution F e a b} [FiniteDimensional ℝ E]

/-- The eigenbasis of the symmetric operator for the metric at z gives
the same increasing principal curvatures as the variational definition. -/
theorem Solution.eigenvalues (u : Solution F e a b) (hx : x ∈ equator e) (hz : 0 < sin z)
    (G : tangentPlane e x) (H : tangentPlane e x →L[ℝ] tangentPlane e x)
    (h : ∀ v : tangentPlane e x, ‖v‖ = 1 →
      grad (u.r t) x v.val = ⟪G,v⟫ ∧ hess (u.r t) x v.val = ⟪H v,v⟫)
    (hd : Module.finrank ℝ (tangentPlane e x) = n) :
    u.mixedK t x z = (fun i => (heightOperator_symm G H (u.r t x) (u.g t x) z).eigenvalues hd i.rev) ∧
      spectrum e x (mixedCurvature (u.r t) x (u.g t x) z) (u.mixedK t x z) := by
  let T := tangentPlane e x
  let R := rootMetric G z
  let A : E →ₗ[ℝ] E := T.subtype.comp (R.toLinearMap.comp T.orthogonalProjectionOnto.toLinearMap)
  have he (v : T) : A v.val = (R v).val := by
    change (R (T.orthogonalProjectionOnto v.val)).val = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hin (v : E) (_ : ⟪v,e⟫ = 0) (_ : ⟪x,v⟫ = 0) :
      ⟪A v,e⟫ = 0 ∧ ⟪x,A v⟫ = 0 :=
    mem_tangentPlane.mp (R (T.orthogonalProjectionOnto v)).property
  have hinj (v : E) (hv : ⟪v,e⟫ = 0) (hw : ⟪x,v⟫ = 0) (ha : A v = 0) : v = 0 := by
    let w : T := ⟨v,mem_tangentPlane.mpr ⟨hv,hw⟩⟩
    have hr : R w = R 0 := by
      rw [map_zero]
      exact Subtype.ext ((he w).symm.trans ha)
    exact congrArg Subtype.val
      ((ContinuousLinearMap.isUnit_iff_bijective.mp (rootMetric_unit G hz)).1 hr)
  have hsurj := tangent_surjective A u.pole hx u.pole hx hin hinj
  let hs := heightOperator_symm G H (u.r t x) (u.g t x) z
  let k := fun i : Fin n => hs.eigenvalues hd i.rev
  let U := (hs.eigenvectorBasis hd).reindex Fin.revPerm
  let V := fun i => (U i : E)
  have hm : Monotone k := fun _ _ hij => hs.eigenvalues_antitone hd (Fin.rev_le_rev.mpr hij)
  have hspec : spectrum e x (mixedCurvature (u.r t) x (u.g t x) z) k := by
    refine spectrum_transport A hin hinj hsurj ?_ (principalQuotient_smul V k)
      ((frame_of_basis U).spectrum hm)
    intro v hv
    let w : T := ⟨v,mem_tangentPlane.mpr ⟨hv.1.2,hv.2⟩⟩
    obtain ⟨hg,hh⟩ := h w hv.1.1
    change mixedH z _ _ (grad _ _ w.val) (hess _ _ w.val) = principalQuotient V k (A w.val)
    rw [hg,hh,he,← heightOperator_rayleigh G w H _ _ hz hv.1.1]
    rw [diagonal_inner hs hd]
    simp only [principalQuotient,V,U,OrthonormalBasis.reindex_apply]
    rfl
  have heq : u.mixedK t x z = k := by
    funext i
    have low : k i ∈ lowerBounds (u.upper t x z i) := by
      rintro r ⟨W,hW,hr⟩
      obtain ⟨v,hv,hn,hk⟩ := (hspec i).2 W hW
      exact hk.trans (hr _ hv hn)
    exact le_antisymm (csInf_le ⟨_,low⟩ (hspec i).1) (le_csInf ⟨_,(hspec i).1⟩ low)
  exact ⟨heq,heq.symm ▸ hspec⟩

theorem Solution.mixed_spectrum (u : Solution F e a b)
    (ht : t ∈ Icc a b) (hx : x ∈ equator e) (hz : 0 < sin z) :
    spectrum e x (mixedCurvature (u.r t) x (u.g t x) z) (u.mixedK t x z) := by
  obtain ⟨G,H,h⟩ := u.spatial_jet ht hx
  have hd : Module.finrank ℝ (tangentPlane e x) = n := by
    have h₁ := finrank_tangentPlane u.pole hx
    have h₂ := u.dimension
    omega
  exact (u.eigenvalues hx hz G H h hd).2

theorem Solution.power_sum (u : Solution F e a b)
    (ht : t ∈ Icc a b) (hx : x ∈ equator e) (hpos : 0 < d)
    (hy : y ∈ Icc d (u.r t x)) (m : ℕ) :
    DifferentiableWithinAt ℝ (fun z => ∑ i, u.mixedK t x z i ^ m) (Icc d (u.r t x)) y := by
  obtain ⟨G,H,h⟩ := u.spatial_jet ht hx
  have hd : Module.finrank ℝ (tangentPlane e x) = n := by
    have h₁ := finrank_tangentPlane u.pole hx
    have h₂ := u.dimension
    omega
  have hn := u.g_nonneg _ ht _ hx
  have hs (z) (hz : z ∈ Icc d (u.r t x)) : 0 < sin z :=
    sin_pos_of_pos_of_lt_pi (hpos.trans_le hz.1) (hz.2.trans_lt (u.radius t ht x hx).2)
  let A := heightOperator G H (u.r t x) (u.g t x)
  have ha : DifferentiableAt ℝ A y := heightOperator_diff G H _ hn (hs _ hy)
  have hp : DifferentiableAt ℝ (fun z => traceCLM (A z ^ m)) y :=
    (traceCLM (E := tangentPlane e x)).differentiableAt.comp y (ha.pow m)
  have he (z) (hz : z ∈ Icc d (u.r t x)) :
      (∑ i, u.mixedK t x z i ^ m) = traceCLM (A z ^ m) := by
    rw [(u.eigenvalues hx (hs _ hz) G H h hd).1]
    exact symmetric_trace _ hd _
  exact hp.differentiableWithinAt.congr he (he y hy)

end Graph
end AncientSphere
