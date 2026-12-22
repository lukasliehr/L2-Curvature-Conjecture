import Curvature.Initial.CompactPair
import Curvature.Initial.Rows
import Curvature.Initial.RowDecomposition.Basic
import Curvature.Initial.CapTests.Hypotheses

/-!
# The pairing as a fixed list of integrated rows

Use the row list before any pair, angle, or test data are fixed.
The normalized operators are those of the compact adjoint formula.
A repeated row in the list contributes once for every occurrence.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NearSupply
open Angular (Sphere Space)
open Parabolic.Graph (Ambient)
open DiagonalCaps (pairing)
open StructuredSymbol (Pair)
open CapTests (Tests)
open Rows (Row)
open RowDecomposition (row ratio bulkSize traceSize)
open CompactPair (output adjoint frequencies kernel I)
open Differentiate (normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def rows := Rows.cap_rows.choose

variable (P : Pair) (f : P.pair.left.inputs) (g : P.pair.right.inputs)

theorem row_sum {w z : Sphere} (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap)
    (x : Ambient) :
    adjoint P x w z = (rows.map fun R => row P R x w z).sum := by
  refine (Rows.cap_rows.choose_spec P hw hz one_pos one_pos x).trans ?_
  simp only [rows,row,CapIncrements.evaluate_eq _ _ _ _ _ hw hz]

theorem decomposition
    (hi : ∀ R : Row, Integrable (kernel P f g (row P R)) ((frequencies P).prod P.G.volumeG)) :
    pairing P.G (output P.pair.left P.G P.b.value f) (output P.pair.right P.G P.c.value g) =
      (rows.map fun R => I P f g (row P R)).sum := by
  rw [CompactPair.formula,← CompactPair.I_list P f g rows (row P) (fun R _ => hi R)]
  exact CompactPair.I_congr P f g fun _ hw _ hz x => row_sum P hw hz x

theorem finite_sum (V : Row → ℂ) (C : Row → ℝ) (s : ℝ) (h : ∀ R, ‖V R‖ ≤ C R * s)
    (l : List Row) : ‖(l.map V).sum‖ ≤ (l.map C).sum * s := by
  induction l with
  | nil => simp
  | cons R l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_mul]
    exact (norm_add_le ..).trans (add_le_add (h R) ih)

end Curvature.Initial.NearSupply
