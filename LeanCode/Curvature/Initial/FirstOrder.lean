import Curvature.Initial.FirstOrder.Tensor
import Curvature.Initial.FirstOrder.Complex

/-!
# Ambient tensors and traces on every prefix

Lemma 53.14 (`st:fd067-1:graph-first-order`). Take m = 1 for a
real tensor, m = 2 for its complexification. The result uses one
constant for all metrics and graphs with the stated preparation,
and includes the incoming inequality without a bulk assumption.
The two real half-order traces for a complex entry recombine by
`Result.complex_trace` and `Result.complex_vanishing`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Label)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open RicciCoordinates (grad)
open Tensor (TField Slot Smooth size derivSize entry)

def tensorCost (m r s : ℕ) (C : ℝ) :=
  constant (Fintype.card (Slot m r s)) C (Tensor.K m r s)

theorem tensorCost_one (m r s : ℕ) (C : ℝ) : 1 ≤ tensorCost m r s C :=
  constant_one ..

theorem first_order {m r s : ℕ} {b C ε : ℝ} {g : Field} {f dt : Label → ℝ}
    (h : GraphMeasures.Data b g f dt) (hcomp : HasCompactSupport (grad g))
    (hC : 1 ≤ C) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hsize : eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε))
    (T : TField m r s) (hT : Smooth b f T) :
    Result b g f (entry T) (size g T) (derivSize b g f T) ε (tensorCost m r s C) :=
  component_estimate h (Tensor.components h T hT.regular) hcomp hC hε hε' hsize

end Curvature.Initial.FirstOrder
