import Curvature.Initial.RowDecomposition.Trace

/-!
# Bulk terms for a separated row

The differentiated field, or product of fields, is kept on one side.
The frozen left field is independent of the right angle and can be
placed on the right without changing the product.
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

open RowFields (Regular)
variable {P : Pair} {K A W : ℝ} {w : Sphere} {b : Rows.Grade} {j l : ℕ} {f : FieldFn}

theorem bulk_payment (P : Pair) (s : Side)
    (hf : eLpNorm (f w) 2 volume ≤ ENNReal.ofReal (A * W))
    (hK : 2*A ≤ budget K) (ha : 0 ≤ A)
    (hp : P.D^j * P.D^l * W ≤ bulkSize P) :
    ENNReal.ofReal (P.D^j) * eLpNorm ((bulk P s l * f) w) 2 volume ≤
      ENNReal.ofReal (budget K * bulkSize P) := by
  have hd := D_nonneg P
  have hh := bulk_two (P := P) hf s l
  refine (mul_le_mul_right hh _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have he := size_nonneg P
  refine ENNReal.ofReal_le_ofReal (le_trans ?_
    (mul_le_mul_of_nonneg_right hK (show 0 ≤ bulkSize P by unfold bulkSize; positivity)))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*A))
  ring

theorem plain_left (hj : b.1 ≤ 1) (hf : Regular P f)
    (he : ∀ w ∈ P.pair.right.cap, eLpNorm (f w) 2 volume ≤ ENNReal.ofReal (A * W))
    (hK : 2*A ≤ budget K) (ha : 0 ≤ A) (hp : P.D^b.1 * P.D^b.2 * W ≤ bulkSize P) :
    Term P (budget K) (bulk P left b.1) (bulk P right b.2 * f) := by
  refine ⟨bulk_bounded ..,(bulk_bounded ..).mul hf.bounded,?_,
    .inl ⟨b.1,hj,rfl,fun w hw => bulk_payment P right (he w hw) hK ha hp⟩⟩
  intro w z x hx
  simp only [Pi.mul_apply,hf.zero z x hx,mul_zero]

theorem plain_right (hj : b.2 ≤ 1) (hf : Regular P f)
    (he : ∀ w ∈ P.pair.left.cap, eLpNorm (f w) 2 volume ≤ ENNReal.ofReal (A * W))
    (hK : 2*A ≤ budget K) (ha : 0 ≤ A) (hp : P.D^b.1 * P.D^b.2 * W ≤ bulkSize P) :
    Term P (budget K) (bulk P left b.1 * f) (bulk P right b.2) := by
  rw [mul_comm (P.D^b.1)] at hp
  refine ⟨(bulk_bounded ..).mul hf.bounded,bulk_bounded ..,?_,
    .inr (.inl ⟨b.2,hj,rfl,fun w hw => bulk_payment P left (he w hw) hK ha hp⟩)⟩
  intro w z x hx
  simp only [Pi.mul_apply,hf.zero w x hx,mul_zero,zero_mul]

variable (H : RowFields.Result P K)
include H

theorem one_budget : 2*K ≤ budget K := by
  unfold budget
  nlinarith [H.one]

theorem same_estimate (s : Side) (a c : Low) (hw : w ∈ (side P s).cap) :
    eLpNorm ((low P s a * low P s c) w) 2 volume ≤
      ENNReal.ofReal (K^2 * (weight P a.kind * weight P c.kind)) := by
  refine (from_fourth (H.first_regular s a) (H.first_regular s c)
    (mul_nonneg (zero_le_one.trans H.one) (RowFields.weight_nonneg P _))
    (H.low s a hw).fourth (H.low s c hw).fourth).trans_eq ?_
  congr 1
  ring

theorem cross_estimate (a c : Low) (hw : w ∈ P.pair.right.cap) :
    eLpNorm (((fun _ : Sphere => frozen P a) * scaled P right c) w) 2 volume ≤
      ENNReal.ofReal ((2*K^2) * (weight P a.kind * weight P c.kind)) := by
  refine (from_fourth (RowRegular.frozen P a) (RowFields.regular_scaled P right c)
    (mul_nonneg (zero_le_one.trans H.one) (RowFields.weight_nonneg P _))
    (H.frozen a) (H.scaled right c hw).fourth).trans_eq ?_
  congr 1
  ring

theorem frozen_term (a c : Low) (hj : b.1 ≤ 1)
    (h : b + (Rows.Piece.cross a c).count = (1,1)) :
    Term P (budget K) (bulk P left b.1)
      (bulk P right b.2 * ((fun _ : Sphere => frozen P a) * scaled P right c)) :=
  plain_left (A := 2*K^2) (W := weight P a.kind * weight P c.kind) hj (Regular_mul (RowRegular.frozen P a) (RowFields.regular_scaled P right c))
    (fun _ hw => cross_estimate H a c hw)
    (by unfold budget; nlinarith [sq_nonneg K]) (by positivity) (cross_power P h)

end Curvature.Initial.RowDecomposition
