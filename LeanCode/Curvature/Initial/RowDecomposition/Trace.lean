import Curvature.Initial.RowDecomposition.Bounds

/-!
# The own-leaf contribution of a cross product

For an ordinary component use the trace increment, including the
divided difference. For a scaled normal use the full trace with its
one factor of separation. Both estimates hold with the same constant.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowDecomposition
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)
open RowFields (weight factor low high scaled frozen increment side symbol)
open CapIncrements (evaluate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open RowFields (Regular FirstBound)
variable {P : Pair} {K : ℝ} {w z : Sphere} {b : Rows.Grade}

def budget (K : ℝ) := 24*K^2

theorem budget_one (hk : 1 ≤ K) : 1 ≤ budget K := by
  unfold budget
  nlinarith

theorem ratio_pos (P : Pair) : 0 < ratio P := div_pos P.caps.scale_pos P.d_pos

theorem ratio_le (P : Pair) : ratio P ≤ 1 := by
  rw [ratio,div_le_one P.d_pos]
  exact (le_mul_of_one_le_left P.caps.scale_pos.le
    (by linarith [P.pair.lower,P.caps.radius] : 1 ≤ P.pair.L)).trans P.pair.separated

theorem gain_le (P : Pair) : RowFields.gain P ≤ 3 * √(ratio P) := by
  have ht := ratio_pos P
  have he : P.caps.scale ≤ 2 * ratio P := by
    refine le_trans (b := P.d * ratio P) ?_ (mul_le_mul_of_nonneg_right P.d_le ht.le)
    rw [ratio,mul_div_cancel₀ _ P.d_pos.ne']
  have hh : √P.caps.scale ≤ 2 * √(ratio P) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact ⟨by positivity,by linarith⟩
  have hm : ratio P ≤ √(ratio P) := Real.le_sqrt_of_sq_le
    (by rw [sq]; exact mul_le_of_le_one_left ht.le (ratio_le P))
  exact (add_le_add hh hm).trans_eq (by ring)

variable (H : RowFields.Result P K)
include H

theorem delta (a : Low) (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (increment P a w) ≤
      ENNReal.ofReal (3*K*weight P a.kind * (√(ratio P) + P.d)) := by
  have hk := zero_le_one.trans H.one
  have hn := RowFields.weight_nonneg P a.kind
  have hd := P.d_pos
  cases h : RowFields.isNormal a with
  | false =>
    refine (H.increment a h hw).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left ((gain_le P).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le) (by norm_num : (0:ℝ) ≤ 3)))
        (by positivity : 0 ≤ K * weight P a.kind)).trans_eq ?_
    ring
  | true =>
    cases a with
    | normal k =>
      refine (H.normal k hw).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk (by norm_num : (1:ℝ) ≤ 3)) hn)
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hd.le (by positivity)
    | _ => contradiction

theorem trace_bound (a c : Low) (h : b + (Rows.Piece.cross a c).count = (1,1)) :
    Trace P (budget K) (bulk P left b.1 * increment P a)
      (bulk P right b.2 * scaled P right c) := by
  intro w hw z hz
  have hk := zero_le_one.trans H.one
  have hn := RowFields.weight_nonneg P a.kind
  have hm := RowFields.weight_nonneg P c.kind
  have hd := P.d_pos
  have hD := D_nonneg P
  have ht := two_power P (s := left) (t := right) (i := a) (j := c) h
  have ha := bulk_trace (delta H a hw) left b.1
  have hb := bulk_trace (H.scaled right c hz).trace right b.2
  refine (mul_le_mul' ha hb).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [traceSize,← mul_assoc (budget K) (size P ^ 2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by unfold budget; positivity : 0 ≤ budget K))
    (by positivity : 0 ≤ √(ratio P) + P.d))
  unfold budget
  ring

theorem trace_term (a c : Low) (h : b + (Rows.Piece.cross a c).count = (1,1)) :
    Term P (budget K) (bulk P left b.1 * increment P a)
      (bulk P right b.2 * scaled P right c) := by
  have ha := RowFields.regular_increment P a
  have hb := RowFields.regular_scaled P right c
  refine ⟨(bulk_bounded ..).mul ha.bounded,(bulk_bounded ..).mul hb.bounded,?_,
    .inr (.inr (trace_bound H a c h))⟩
  intro w z x hx
  simp only [Pi.mul_apply,ha.zero w x hx,mul_zero,zero_mul]

end Curvature.Initial.RowDecomposition
