module

public import AncientSphere.LocalChart
public import AncientSphere.BundleNormal

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Bundle
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {P N : ℝ → Y → E} {J : Set ℝ}
  {t : ℝ} {y : Y} {z : D n}
namespace LocalChart

variable [FiniteDimensional ℝ E] [CompactSpace Y]

theorem projection (A : LocalChart J P N y n) (hJ : IsOpen J)
    (ht : t ∈ J) (hz : z ∈ A.p.source) (hc : Continuous (P t)) (hi : Function.Injective (P t)) :
    ∃ B : E → D n, ContDiffAt ℝ ∞ B (P t (A.p z)) ∧ B (P t (A.p z)) = z ∧
      ∀ᶠ q in 𝓝 (P t (A.p z)), q ∈ range (P t) → P t (A.p (B q)) = q := by
  let L := proj (jacobian P A.p t z)
  let C := fun x => L x - L (P t (A.p z))
  let g := C ∘ P t ∘ A.p
  have hc' : ContDiff ℝ ∞ C := L.contDiff.sub contDiff_const
  have hs : Variation.Smooth g z := by
    filter_upwards [A.p.open_source.mem_nhds hz] with q hq
    exact hc'.contDiffAt.comp q (A.sliceX hJ ht hq)
  have hd : fderiv ℝ g z = ContinuousLinearMap.id ℝ (D n) := by
    have hh : HasFDerivAt C L (P t (A.p z)) := L.hasFDerivAt.sub_const _
    rw [show g = _ from rfl, fderiv_comp z (f := P t ∘ A.p) hh.differentiableAt
      ((A.sliceX hJ ht hz).differentiableAt (by simp)),Function.comp_apply,hh.fderiv]
    exact ContinuousLinearMap.ext fun w => proj_left (A.regular _ ht _ hz) w
  have h0 : g z = 0 := sub_self _
  obtain ⟨b,hb,hb',_,hl,_⟩ := inverse_local hs hd h0
  have he : C (P t (A.p z)) = 0 := h0
  refine ⟨b ∘ C,?_,by rw [Function.comp_apply,he,hb'],?_⟩
  · have hh : ContDiffAt ℝ ∞ b (C (P t (A.p z))) := he.symm ▸ hb.self_of_nhds
    exact hh.comp _ hc'.contDiffAt
  have hu : A.p '' {w | b (g w) = w} ∈ 𝓝 (A.p z) := A.p.image_mem_nhds hz hl
  rw [(hc.isClosedEmbedding hi).isInducing.nhds_eq_comap] at hu
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp hu
  filter_upwards [hU] with q hq
  rintro ⟨i,rfl⟩
  obtain ⟨w,hw,rfl⟩ := hsub (show i ∈ P t ⁻¹' U from hq)
  change P t (A.p (b (g w))) = _
  rw [show b (g w) = w from hw]

theorem patches (c : ∀ i, Nonempty (LocalChart (Iio 0) P N i n))
    (hc : ∀ t < 0, Continuous (P t)) (hi : ∀ t < 0, Function.Injective (P t))
    (i : Y) : Nonempty (Patch P N i n) := by
  obtain ⟨A⟩ := c i
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (A.p.open_source.mem_nhds A.zero)
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  let f := fun z : D n => r • z
  have hmap : MapsTo f (Metric.ball 0 2) A.p.source := by
    intro w hw
    apply hs
    rw [Metric.mem_ball,dist_zero_right]
    change ‖r • w‖ < δ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [Metric.mem_ball,dist_zero_right] at hw
    linarith only [mul_lt_mul_of_pos_left hw hr,show r=δ/2 by rfl]
  let g := fun z : V n => (z.1,f z.2)
  have hg : ContDiff ℝ ∞ g := by unfold g f; fun_prop
  have hm : MapsTo g (Iio (0:ℝ) ×ˢ Metric.ball 0 2) (Iio 0 ×ˢ A.p.source) :=
    fun _ hw => ⟨hw.1,hmap hw.2⟩
  refine ⟨⟨A.p ∘ f,by simp [f,A.center],?_,?_,A.position.comp hg.contDiffOn hm,
    A.normal.comp hg.contDiffOn hm,?_⟩⟩
  · rw [Set.image_comp]
    have hp : f '' Metric.ball 0 (1/2) ∈ 𝓝 0 := by
      let H : D n ≃ₜ D n := Homeomorph.smulOfNeZero r hr.ne'
      have hh := H.toOpenPartialHomeomorph.image_mem_nhds (mem_univ (0 : D n))
        (Metric.ball_mem_nhds (0 : D n)
        (by norm_num : (0:ℝ) < 1/2))
      change H '' Metric.ball 0 (1/2) ∈ 𝓝 (H 0) at hh
      rw [show H 0 = 0 from smul_zero r] at hh
      exact hh
    simpa only [A.center] using A.p.image_mem_nhds A.zero hp
  · exact A.p.continuousOn.comp (show Continuous f by unfold f; fun_prop).continuousOn hmap
  · intro s hs' w hw
    obtain ⟨B,hB,hb,hq⟩ := A.projection isOpen_Iio hs' (hmap hw) (hc s hs') (hi s hs')
    refine ⟨fun x => r⁻¹ • B x,by fun_prop,?_,?_⟩
    · simp [hb,f,hr.ne']
    · filter_upwards [hq] with x hx
      simpa [f,hr.ne'] using hx
end LocalChart
end Bundle
end AncientSphere
