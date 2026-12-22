import Curvature.Initial.NearSupply.Basic

/-!
# Assembly of the separated pair estimate

Lemma `st:initial-dd:near-supply:estimate` from the row estimates
of `st:fd084-1:integrate-row`. The finite list is independent
of both the data and the frequency. For admissible tuples the
separation threshold is exactly four times the cap constant.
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

def separation (a : Parameters) := max 1 (4 * a.c)

theorem separation_one (a : Parameters) : 1 ≤ separation a := le_max_left ..

theorem separation_eq {a : Parameters} {P : Pair} (h : For a P) :
    separation a = 4 * a.c := by
  rw [separation,max_eq_right]
  linarith only [h.c,P.caps.radius]

theorem separated {a : Parameters} {P : Pair} (h : For a P) :
    separation a * P.caps.scale ≤ P.d := by
  rw [separation_eq h,← h.c]
  exact (mul_le_mul_of_nonneg_right P.pair.lower P.caps.scale_pos.le).trans P.pair.separated

variable {a : Parameters}

theorem assembly (h : RowsBound a) :
    ∃ C : ℝ, 1 ≤ C ∧ Bound a C (separation a) := by
  choose D _ hd using h
  let C := (rows.map D).sum
  refine ⟨max 1 C,le_max_left ..,fun P hp _ f g => ⟨CompactPair.mem_left P f,
    CompactPair.mem_right P g,?_⟩⟩
  have he (R : Row) := hd R P hp f g
  rw [decomposition P f g (fun R => (he R).1)]
  have hh (R : Row) : ‖I P f g (row P R)‖ ≤ D R * (factor P * ‖f.val‖ * ‖g.val‖) :=
    (he R).2.trans_eq (by ring)
  refine (finite_sum _ _ _ hh rows).trans ?_
  have hn := factor_nonneg P
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 C)
    (by positivity : 0 ≤ factor P * ‖f.val‖ * ‖g.val‖)).trans_eq (by ring)

theorem estimate (h : RowsBound a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ L : ℝ, 1 ≤ L ∧ Bound a C L := by
  obtain ⟨C,hC,hb⟩ := assembly h
  exact ⟨C,hC,separation a,separation_one a,hb⟩

end Curvature.Initial.NearSupply
