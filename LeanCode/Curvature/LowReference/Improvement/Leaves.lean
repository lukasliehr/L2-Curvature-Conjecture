import Curvature.LowReference.Improvement.Sizes
import Curvature.LowReference.Prefix.ConnectionData
import Curvature.LowReference.Prefix.Remainder

/-!
# The linear norms on the closed leaves

For step 2 of Lemma `st:fd180-2:uniform`. The remainder lemma bounds the first and second
derivatives of the potential and of the remainder `E₀` on every leaf, both caps included. By
`A = curl B + E₀` the spatial derivatives of A have the same bound `Cm` in `L²`. These are the norms
E in the bilinear lemma and the linear sum in the fixed connection corollary.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Two bounds by real numbers with the same factor. -/
theorem add_scaled {x y : ℝ≥0∞} {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hx : x ≤ ENNReal.ofReal (a*s)) (hy : y ≤ ENNReal.ofReal (b*s)) :
    x + y ≤ ENNReal.ofReal ((a+b)*s) := by
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg ha hs) (mul_nonneg hb hs)]
  exact add_le_add hx hy

namespace Prefix.RemainderBounds

variable {Q : PrefixChoices p} {M d ε C t : ℝ} {N : Prefix.{u} Q M d ε} (H : N.RemainderBounds C)
    (ht : t ∈ Icc 0 N.record.S)
include H

section Leaf

include ht

/-- The derivatives of the potential on a leaf. -/
theorem potential_leaf : let B := N.record.datum.framed
    B.leafSize t 6 (B.d N.record.potentials) ≤ ENNReal.ofReal (C*(M*ε)) ∧
    B.leafSize t 2 (B.d (B.d N.record.potentials)) ≤ ENNReal.ofReal (C*(M*ε)) ∧
    B.leafSize t 2 (B.d (B.dt N.record.potentials)) ≤ ENNReal.ofReal (C*(M*ε)) := by
  intro B
  have h := H.leaf t ht
  refine ⟨(le_add_self.trans le_self_add).trans h,?_,?_⟩
  · refine le_trans ?_ (le_add_self.trans h)
    exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  · refine le_trans ?_ (le_add_self.trans h)
    exact le_add_self.trans le_self_add

/-- The remainder on a leaf. -/
theorem error_leaf : let B := N.record.datum.framed
    B.leafSize t 6 N.record.remainder ≤ ENNReal.ofReal (C*(M*ε)^2) ∧
    B.leafSize t 2 (B.d N.record.remainder) ≤ ENNReal.ofReal (C*(M*ε)^2) ∧
    B.leafSize t 3 (B.d N.record.remainder) ≤ ENNReal.ofReal (C*(M*ε)^2) := by
  intro B
  have h := le_self_add.trans (H.remainder_leaf t ht)
  exact ⟨le_self_add.trans h,(le_self_add.trans le_add_self).trans h,
    (le_add_self.trans le_add_self).trans h⟩

/-- The spatial derivatives of A on a leaf, `‖dA‖_{2,t} ≤ 3Cm`. -/
theorem connection_leaf (hC : 0 ≤ C) (hm : M*ε ≤ 1) : let B := N.record.datum.framed
    B.leafSize t 2 (B.d B.pairs) ≤ ENNReal.ofReal (3*C*(M*ε)) := by
  intro B
  have hm₀ : 0 ≤ M*ε := N.record.q.m_pos.le
  have h₁ : ENNReal.ofReal √2 ≤ ENNReal.ofReal 2 :=
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have h₂ : (M*ε)^2 ≤ M*ε := by
    rw [sq]
    exact mul_le_of_le_one_left hm₀ hm
  refine (N.record.gradient_leaf ht).trans ((add_le_add (H.error_leaf ht).2.1
    (mul_le_mul' h₁ (H.potential_leaf ht).2.1)).trans ?_)
  rw [← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left h₂ hC
  linarith

end Leaf

/-- The remainder in `L²_tL⁶` and `L²_tL^∞`, each at most `Cm²` because `S ≤ 1`. -/
theorem error_time (hC : 0 ≤ C) :
    N.record.datum.framed.mixed 2 6 N.record.remainder ≤ ENNReal.ofReal (C*(M*ε)^2) ∧
    N.record.remainderNorm ≤ ENNReal.ofReal (C*(M*ε)^2) := by
  have hS : √N.record.S ≤ 1 := Real.sqrt_le_one.mpr N.record.length.2
  constructor
  · refine (Optical.Lapse.Fields.mixed_two_le 6 N.record.remainder).trans ?_
    refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hS)).trans ?_
    exact Optical.Lapse.Fields.mixed_top_of_leaf fun t ht => (H.error_leaf ht).1
  · refine H.norm.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hS) (sq_nonneg _)

end Prefix.RemainderBounds

end Curvature.NormalRecord
