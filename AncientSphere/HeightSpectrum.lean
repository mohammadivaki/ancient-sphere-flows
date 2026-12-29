module

public import AncientSphere.Graph

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace AncientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 
namespace Graph
open Real
open scoped NNReal
variable {n : ℕ} [NeZero n] {F : (Fin n → ℝ) → ℝ}
variable {a b t d B y z : ℝ} {e x : E} {u w : Solution F e a b}

/-- Admissible first heights for the mixed form on a fixed time slab.
The estimates also apply if we lower the left endpoint of Q in (6.3). -/
structure Heights (u : Solution F e a b) (t : ℝ) (x : E) (d B : ℝ) : Prop where
  time : t ∈ Icc a b
  base : x ∈ equator e
  half : u.r t x ≤ π/2
  pos : 0 < d
  const_pos : 0 < B
  lower : 1 ≤ B * sin d
  factor : slopeFactor d (u.g t x) ≤ B

def Solution.upper (u : Solution F e a b) (t : ℝ) (x : E) (z : ℝ) (i : Fin n) :=
  upperValues e x (mixedCurvature (u.r t) x (u.g t x) z) i.val

/-- The eigenvalues of h(z,u) in increasing order. -/
def Solution.mixedK (u : Solution F e a b) (t : ℝ) (x : E) (z : ℝ) (i : Fin n) :=
  sInf (u.upper t x z i)

/-- The right hand side Φ in (6.3) with the second height and both
spatial derivatives fixed. -/
def Solution.phi (u : Solution F e a b) (t : ℝ) (x : E) (z : ℝ) :=
  -F (u.mixedK t x z) * slopeFactor z (u.g t x)

namespace Heights

variable (q : Heights u t x d B)
include q

omit [NeZero n] in
lemma sine (hz : z ∈ Icc d (u.r t x)) :
    0 < sin z ∧ 1 ≤ B * sin z ∧ slopeFactor z (u.g t x) ≤ B := by
  have hd := q.pos
  have hs := sin_pos_of_pos_of_lt_pi hd (by linarith [hz.1,hz.2,q.half,pi_pos])
  have se := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hz.2.trans q.half) hz.1
  exact ⟨hs.trans_le se, q.lower.trans (mul_le_mul_of_nonneg_left se q.const_pos.le),
    (factor_anti hs se (u.g_nonneg _ q.time _ q.base)).trans q.factor⟩

omit [NeZero n] in
lemma upper_bound (hz : z ∈ Icc d (u.r t x)) (i : Fin n) :
    u.k t x i + (2*B^2*u.k t x i + B^2*(B^2+2))*(u.r t x-z) ∈ u.upper t x z i := by
  obtain ⟨U,hU,hk⟩ := (u.curv t q.time x q.base i).1
  refine ⟨U,hU,?_⟩
  intro v hv hn
  exact mixedH_change (q.pos.trans_le hz.1) q.const_pos (q.sine hz).2.1 hz.2 q.half
    (u.g_nonneg _ q.time _ q.base) (u.convex _ q.time _ q.base i) (hk v hv hn)

lemma bounded (hz : z ∈ Icc d (u.r t x)) (i : Fin n) :
    0 ∈ lowerBounds (u.upper t x z i) := by
  rintro r ⟨U,hU,hr⟩
  obtain ⟨v,hv,hn,_⟩ := (u.curv t q.time x q.base i).2 U hU
  have hd : direction e x v := ⟨⟨hn,(hU.2 _ hv).1⟩,(hU.2 _ hv).2⟩
  refine le_trans ?_ (hr v hv hn)
  exact (mixedH_segment q.pos q.half (u.g_nonneg _ q.time _ q.base)
    (u.normal_nonneg q.time q.base hd) hz).1

lemma nonneg (hz : z ∈ Icc d (u.r t x)) : 0 ≤ u.mixedK t x z :=
  fun i => le_csInf ⟨_,q.upper_bound hz i⟩ (q.bounded hz i)

lemma diagonal (hd : d ≤ u.r t x) : u.mixedK t x (u.r t x) = u.k t x := by
  have hz : u.r t x ∈ Icc d (u.r t x) := ⟨hd,le_rfl⟩
  funext i
  apply le_antisymm
  · have hh := q.upper_bound hz i
    rw [sub_self,mul_zero,add_zero] at hh
    exact csInf_le ⟨_,q.bounded hz i⟩ hh
  · refine le_csInf ⟨_,q.upper_bound hz i⟩ ?_
    rintro r ⟨U,hU,hr⟩
    obtain ⟨v,hv,hn,hk⟩ := (u.curv t q.time x q.base i).2 U hU
    have hh := hr _ hv hn
    rw [mixedCurvature,mixedH_diag (q.sine hz).1 (u.g_nonneg _ q.time _ q.base)] at hh
    exact hk.trans hh

omit [NeZero n] in
lemma contact (hm : MaxAt u w t x) (hz : w.r t x ∈ Icc d (u.r t x)) :
    w.k t x ≤ u.mixedK t x (w.r t x) := by
  intro i
  refine le_csInf ⟨_,q.upper_bound hz i⟩ ?_
  rintro r ⟨U,hU,hr⟩
  obtain ⟨v,hv,hn,hle⟩ := (w.curv t q.time x q.base i).2 U hU
  obtain ⟨hgrad,hh⟩ := hm.jet q.time q.base (v := v) ⟨⟨hn,(hU.2 _ hv).1⟩,(hU.2 _ hv).2⟩
  have hc := hr v hv hn
  rw [mixedCurvature,hm.grad_eq q.time q.base,hgrad] at hc
  exact hle.trans ((mixed_contact_order (q.pos.trans_le hz.1) hz.2 q.half
    (w.g_nonneg _ q.time _ q.base) hh).trans hc)

/-- Moving the first height down preserves a uniform positive lower
bound in the strictly convex case. The factor only involves the metric. -/
lemma lower_bound (hy : y ∈ Icc d (u.r t x)) (hz : z ∈ Icc d (u.r t x)) (hyz : y ≤ z)
    (i : Fin n) : u.mixedK t x z i ≤ u.mixedK t x y i * (1+B*(z-y)) := by
  have hp := q.const_pos
  have hδ := sub_nonneg.mpr hyz
  have hdiv : 0 < 1+B*(z-y) := by positivity
  apply (div_le_iff₀ hdiv).mp
  refine le_csInf ⟨_,q.upper_bound hy i⟩ ?_
  intro r hr
  have hr0 := q.bounded hy i hr
  apply (div_le_iff₀ hdiv).mpr
  apply csInf_le ⟨_,q.bounded hz i⟩
  obtain ⟨U,hU,hk⟩ := hr
  refine ⟨U,hU,?_⟩
  intro v hv hn
  specialize hk _ hv hn
  have hg := u.g_nonneg _ q.time _ q.base
  have h0 := q.pos.trans_le hy.1
  have ss := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hz.2.trans q.half) hyz
  have sy := (q.sine hy).1
  have sz := (q.sine hz).1
  rw [mixedCurvature,mixedH,div_le_iff₀ (denom_pos _ sy hg)] at hk
  rw [mixedCurvature,mixedH,div_le_iff₀ (denom_pos _ sz hg)]
  refine le_trans ((eq_6_2 q.half hg).antitoneOn ⟨h0,hy.2⟩ ⟨h0.trans_le hyz,hz.2⟩ hyz) (hk.trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr0
  rw [denom,denom,← mul_assoc, mul_comm (1+_)]
  exact mul_le_mul (factor_change hp (q.sine hy).2.1 ss hyz hg)
    (add_le_add (pow_le_pow_left₀ sy.le ss 2) le_rfl) (by positivity)
    (mul_nonneg (zero_le_one.trans (factor_one sz hg)) hdiv.le)

end Heights
end Graph
end AncientSphere

