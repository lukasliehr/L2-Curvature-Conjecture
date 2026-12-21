import Curvature.Einstein.StateEquation.Coefficients

/-!
# Recovering the state rows from the contracted wave equation

Part 5, `st:fd029-6:state-equation`. A single contraction gives the
velocity row, and equality of the mixed derivatives gives the three
spatial rows. No time evolution or initial data are assumed here.
-/

open Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.StateEquation
open Reduction (E State A₀ A decode domain)

variable {z : E} {U : State} {D : Fin 4 → State}

private theorem velocity
    (hw : (∑ i, ∑ j, (decode z).val⁻¹ i j • Reduction.row j (D i)) = Reduction.source z U)
    (hm : ∀ j : Fin 3, Reduction.row j.succ (D 0) = Reduction.row 0 (D j.succ)) :
    (decode z).val⁻¹ 0 0 • Reduction.row 0 (D 0) +
      (∑ j : Fin 3, ((2 * Einstein.row (decode z).val⁻¹ j) • Reduction.row 0 (D j.succ) +
        Reduction.spatialAct z (D j.succ) j)) = Reduction.source z U := by
  refine Eq.trans ?_ hw
  symm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Fin.sum_univ_succ, ← add_assoc, hm j, (Einstein.symm (decode z)).inv.apply 0 j.succ,
    ← add_smul, ← two_mul]
  rfl

theorem rows (hz : z ∈ domain)
    (hw : (∑ i, ∑ j, (decode z).val⁻¹ i j • Reduction.row j (D i)) = Reduction.source z U)
    (hm : ∀ j : Fin 3, Reduction.row j.succ (D 0) = Reduction.row 0 (D j.succ)) :
    A₀ z (D 0) + (∑ j : Fin 3, A z j (D j.succ)) = T z U U := by
  rw [T_diag hz]
  apply Reduction.state_ext
  intro i
  rw [map_add, map_sum, Reduction.row_timeRow]
  cases i using Fin.cases with
  | zero =>
    rw [if_pos rfl, Reduction.A₀_time, ← velocity hw hm]
    simp only [Reduction.A_time, neg_mul, neg_smul, sub_eq_add_neg, neg_add,
      ← Finset.sum_neg_distrib]
  | succ i =>
    rw [if_neg (Fin.succ_ne_zero i), Reduction.A₀_space, Reduction.spatialAct,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have he : spatial (decode z).val⁻¹ j i = spatial (decode z).val⁻¹ i j :=
      (Einstein.symm (decode z)).inv.apply _ _
    rw [Reduction.A_space, hm j, he, neg_smul, add_neg_cancel]

theorem solved (hz : z ∈ domain) {Y : Gradient} {V : State}
    (h : A₀ z V + (∑ j, A z j (Y j)) = T z U U) :
    V = P z Y + Q z U U := by
  apply (Reduction.invertible hz).injective
  rw [map_add, A₀_P hz, ← T_apply, ← h, add_comm, add_assoc, add_neg_cancel, add_zero]

end Curvature.Einstein.StateEquation
