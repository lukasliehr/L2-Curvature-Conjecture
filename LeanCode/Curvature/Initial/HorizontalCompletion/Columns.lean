import Curvature.Initial.HorizontalCompletion.Recovery

/-!
# Completeness for both frame columns in the original metric norm
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCompletion
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open ForcedStrip
open ForcedStrip.Norms (Horizontal size)
open ForcedStrip.Leaf (Row RepresentsC ComplexField Columns part combined pull tensorSize lpRow
  SmoothRow MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow Completed)
open HorizontalCalculus (LeafData)
open HorizontalTensor (tensor_nonneg column_nonneg cost)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open HorizontalTensor (single_column column_sum)

variable {a : Columns r t} {v : ℕ → Columns r t}

theorem component (a : Columns r t) (i : Fin 2) :
    lpRow F g w s 2 (a i) ≤ columnNorm F g w s a := by
  apply eLpNorm_mono_real
  intro y
  rw [Real.norm_of_nonneg (show 0 ≤ F.pullScalar w (tensorSize g (a i)) s y
    from tensor_nonneg ..)]
  exact single_column ..

include h

theorem columns_upper (ha : Meas F w s a) :
    columnNorm F g w s a ≤ ∑ i, lpRow F g w s 2 (a i) := by
  let f := fun i => F.pullScalar w (tensorSize g (a i)) s
  have hh := eLpNorm_sum_le (f := f) (s := Finset.univ)
    (fun i _ => lengths h (ha i)) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine le_trans ?_ hh
  apply eLpNorm_mono_real
  intro y
  rw [Real.norm_of_nonneg (show 0 ≤ F.pullScalar w (columnSize g a) s y
    from column_nonneg ..), Finset.sum_apply]
  exact column_sum ..

theorem column_complete (hv : ∀ n, Meas F w s (v n))
    (hf : ∀ n, columnNorm F g w s (v n) < ⊤)
    (ht : Tendsto (fun n : ℕ × ℕ => columnNorm F g w s (v n.1-v n.2)) atTop (𝓝 0)) :
    ∃ a : Columns r t, Meas F w s a ∧ columnNorm F g w s a < ⊤ ∧
      Tendsto (fun n => columnNorm F g w s (v n-a)) atTop (𝓝 0) := by
  have he (i : Fin 2) := lp_complete h (v := fun n => v n i)
    (fun n => hv n i) (fun n => (component (v n) i).trans_lt (hf n))
    (squeeze ht fun n => component (v n.1-v n.2) i)
  choose a ha hfinite hc using he
  refine ⟨a,ha,(columns_upper h ha).trans_lt
    (ENNReal.sum_lt_top.mpr fun i _ => hfinite i),?_⟩
  have hh := tendsto_finsetSum (a := fun _ => (0:ℝ≥0∞)) Finset.univ (fun i _ => hc i)
  rw [Finset.sum_const_zero] at hh
  exact squeeze hh fun n => columns_upper h (meas_sub (hv n) ha)

end Curvature.Initial.HorizontalCompletion
