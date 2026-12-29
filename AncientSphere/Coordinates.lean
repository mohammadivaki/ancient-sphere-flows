module

public import AncientSphere.GeodesicSphere
public import AncientSphere.PrincipalGeodesic

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


open AncientSphere.Graph Real
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
variable {K : ℝ → Set E} {M : ℝ → Set (E × E)} {J : Set ℝ}
variable {P N : ℝ → X → E} {k : ℝ → X → Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
variable {e x : E} {L : E ≃ₗᵢ[ℝ] E} {a b t : ℝ}

/-- The upper limit in Theorem 1.2. The order filter on the open time
interval treats a finite and an infinite left endpoint in the same way.
The supremum is taken in the extended reals. -/
def pastLimsup (F : (Fin n → ℝ) → ℝ) (k : ℝ → X → Fin n → ℝ) : EReal :=
  limsup (fun t : Round.times (diag F) => ⨆ z : X, ((∑ i, k t.val z i : ℝ) : EReal)) atBot

omit [TopologicalSpace X] in
theorem boundedPast_iff_limsup (hF : Speed F) :
    BoundedPast F k ↔ pastLimsup F k < ⊤ := by
  let I := Round.times (diag F)
  have ht := hF.on_diagonal.clock_mem (r := π/4) ⟨by positivity,by linarith [pi_pos]⟩
  let : Nonempty I := ⟨⟨_,ht⟩⟩
  constructor
  · rintro ⟨s,hs,H,hH⟩
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_top H)
    unfold pastLimsup
    refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_le_atBot (⟨s,hs⟩ : I)] with t hts
    exact iSup_le fun z => EReal.coe_le_coe_iff.mpr (hH _ t.property hts z)
  · intro h
    obtain ⟨r,hr,_⟩ := EReal.exists_rat_btwn_of_lt h
    unfold pastLimsup at hr
    obtain ⟨s,hs⟩ := eventually_atBot.mp (eventually_lt_of_limsup_lt hr)
    refine ⟨s.val,s.property,(r : ℝ),?_⟩
    intro t ht' hle z
    apply EReal.coe_le_coe_iff.mp
    exact le_trans (le_iSup (fun y : X => ((∑ i, k t y i : ℝ) : EReal)) z)
      (hs (⟨t,ht'⟩ : I) hle).le

/-- The lift by the inward unit normal. -/
def normalGraph (P N : ℝ → X → E) (t : ℝ) :=
  range fun i => (P t i,N t i)

/-- A convex flow in material coordinates. The local defining function
describes the moving boundary. The principal coordinates specify the first
derivatives of the immersion and its normal in each time slice. -/
structure ClassicalSolution (F : (Fin n → ℝ) → ℝ) (K : ℝ → Set E)
    (P N : ℝ → X → E) (k : ℝ → X → Fin n → ℝ) : Prop where
  position : ContinuousOn (Function.uncurry P) (Round.times (diag F) ×ˢ univ)
  normal : ContinuousOn (Function.uncurry N) (Round.times (diag F) ×ˢ univ)
  normal_time : ∀ t ∈ Round.times (diag F), ∀ z, DifferentiableAt ℝ (fun s => N s z) t
  sphere : ∀ t ∈ Round.times (diag F), ∀ z, ‖P t z‖ = 1
  unit : ∀ t ∈ Round.times (diag F), ∀ z, ‖N t z‖ = 1
  tangent : ∀ t ∈ Round.times (diag F), ∀ z, ⟪P t z,N t z⟫ = 0
  body : ∀ t ∈ Round.times (diag F), Body (K t) (normalGraph P N t)
  covers : ∀ t ∈ Round.times (diag F), Covers (K t) (normalGraph P N t)
  convex : ∀ t ∈ Round.times (diag F), ∀ z i, 0 ≤ k t z i
  injective : ∀ t ∈ Round.times (diag F), Function.Injective (P t)
  defining : ∀ t ∈ Round.times (diag F), ∀ i, DefinedAt P N t i
  ordered : ∀ t ∈ Round.times (diag F), ∀ i, Monotone (k t i)
  kc : ContinuousOn (Function.uncurry k) (Round.times (diag F) ×ˢ univ)
  charts : PrincipalCoordinates (Round.times (diag F)) P N k
  motion : ∀ t ∈ Round.times (diag F), ∀ z,
    HasDerivAt (fun s => P s z) (F (k t z) • N t z) t

theorem ClassicalSolution.embedded (f : ClassicalSolution F K P N k) :
    Embedded F K (normalGraph P N) P N k := by
  refine ⟨⟨f.position,f.normal,f.normal_time,f.sphere,f.unit,f.tangent,
    fun _ _ => rfl,f.body,f.covers,f.convex,?_,f.motion⟩,
    f.injective,f.defining,f.ordered,f.kc⟩
  apply f.charts.tangents (fun _ _ => rfl) f.sphere _ f.tangent
  intro t ht z y
  have b := f.body t ht
  exact (b.supports _ ⟨y,rfl⟩).2 _ (b.boundary _ ⟨z,rfl⟩)

/-- Theorem 1.2 with the upper limit and the two alternatives of the article. -/
theorem theorem_1_2_coordinates [FiniteDimensional ℝ E] [NeZero n] [CompactSpace X] [Nonempty X]
    (dim : Module.finrank ℝ E = n+2) (hF : Speed F) (f : ClassicalSolution F K P N k)
    (hH : pastLimsup F k < ⊤)
    (reg : (∀ t ∈ Round.times (diag F), ∀ z i, 0 < k t z i) ∨ ContDiffOn ℝ 1 F (Ici 0)) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ t ∈ Round.times (diag F),
      ∃ r ∈ Ioc (0:ℝ) (π/2), range (P t) = geodesicSphere e r :=
  theorem_1_2 dim hF f.embedded ((boundedPast_iff_limsup hF).mpr hH) reg

end AncientSphere

