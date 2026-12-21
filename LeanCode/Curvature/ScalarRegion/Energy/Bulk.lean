import Curvature.ScalarRegion.Energy.Pointwise
import Curvature.ScalarRegion.Energy.Bound

/-!
# Integrated estimates for both scalar currents

Lemma 124.7 (`st:fm187-1:cut-energy`). The source uses slice
Cauchy–Schwarz. The column products are bounded in space-time,
and the acceleration is estimated by its essential supremum.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.Frame
open Bel Energy

variable {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)

theorem value_bulk :
    Z.bulk .value ≤ 2 * (Z.V.toReal * (F.E Z).toReal) := by
  have hc := R.bulk_mem (Z.square_values.cont.sqrt.mul (F.square_partial Z).cont.sqrt)
  refine (integral_mono_ae (R.bulk_integrable (Z.good .value)).abs (hc.const_mul 2)
    (R.ae_bulk.mono fun _ hp => F.value_pointwise Z hp)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((Z.square_values.product_bulk F (F.top_bound Z).1 (F.square_partial Z)).trans
      (mul_le_mul_of_nonneg_right (Z.square_values.bulk_root_le F Z.value_bound.1)
        ENNReal.toReal_nonneg)) (by norm_num)

theorem acc_bulk :
    (∫ p, Real.sqrt (F.accSq p) * F.partialSq Z p ∂R.bulkMeasure) ≤
      F.Aacc.toReal * (F.E Z).toReal ^ 2 := by
  have he := F.square_partial Z
  have hi := R.bulk_mem (F.square_acc.cont.sqrt.mul he.cont)
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (he.bulk_le_sup F (F.top_bound Z).1) ENNReal.toReal_nonneg)
  rw [← integral_const_mul]
  refine integral_mono_ae hi ((R.bulk_mem he.cont).const_mul _) ?_
  filter_upwards [R.ae_bulk,F.finite_acc.2] with p hp ha
  exact mul_le_mul_of_nonneg_right ha (he.pos p hp)

theorem column_bulk :
    (∫ p, ∑ j, Real.sqrt (F.contractionSq Z j p) * Real.sqrt (F.partialSq Z p) ∂R.bulkMeasure) ≤
      (∑ j, (F.Kj Z j).toReal) * (F.E Z).toReal := by
  have he := F.square_partial Z
  erw [integral_finsetSum _ (fun j _ => R.bulk_mem
    ((F.square_contraction Z j).cont.sqrt.mul he.cont.sqrt)),Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (F.square_contraction Z j).product_bulk F (F.top_bound Z).1 he

theorem energy_bulk :
    Z.bulk .energy ≤
      ((F.G₁ Z).toReal + ∑ j, (F.Kj Z j).toReal) * (F.E Z).toReal +
        F.Aacc.toReal * (F.E Z).toReal ^ 2 := by
  have he := F.square_partial Z
  have hg := R.bulk_mem ((F.square_source Z).cont.sqrt.mul he.cont.sqrt)
  have hc := R.bulk_mem (continuousOn_finsetSum Finset.univ fun j _ =>
    (F.square_contraction Z j).cont.sqrt.mul he.cont.sqrt)
  have ha := R.bulk_mem (F.square_acc.cont.sqrt.mul he.cont)
  refine (integral_mono_ae (R.bulk_integrable (Z.good .energy)).abs
    ((hg.fun_add hc).fun_add ha) (R.ae_bulk.mono fun _ hp => F.energy_pointwise Z hp)).trans ?_
  erw [integral_add (hg.fun_add hc) ha,integral_add hg hc,add_mul]
  exact add_le_add (add_le_add
    ((F.square_source Z).product_slices F (F.top_bound Z).1 he)
    (F.column_bulk Z)) (F.acc_bulk Z)

end Curvature.ScalarRegion.Frame
