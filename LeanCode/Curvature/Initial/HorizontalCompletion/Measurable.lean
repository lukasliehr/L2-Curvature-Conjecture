import Curvature.Initial.HorizontalTensor

/-!
# Measurability of metric lengths on the chart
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

variable {u v : ComplexField r t} {a b : Columns r t}

theorem measurable_sub (hu : MeasurableRow F w s u) (hv : MeasurableRow F w s v) :
    MeasurableRow F w s (u-v) := fun i => (hu i).sub (hv i)

abbrev Meas (F : Phase) (w : Sphere) (s : ℝ) (a : Columns r t) :=
  ∀ i, MeasurableRow F w s (a i)

theorem meas_sub (ha : Meas F w s a) (hb : Meas F w s b) : Meas F w s (a-b) :=
  fun i => measurable_sub (ha i) (hb i)

include h

theorem lengths (hu : MeasurableRow F w s u) :
    AEStronglyMeasurable (F.pullScalar w (tensorSize g u) s) (F.chartArea g w s) := by
  let X := fun y => F.X w (s,y)
  have he (f : ℂ → ℝ) (hf : Continuous f) :
      AEStronglyMeasurable (fun y => Norms.magnitude g (part f u) (X y) ^ 2) volume := by
    simp only [Norms.magnitude, Norms.length_sq (h.metric _),dotProduct,Matrix.mulVec,
      Norms.matrix_apply,part]
    have hv (j : Slot r t) : AEStronglyMeasurable (fun y => f (u j (X y))) volume :=
      hf.comp_aestronglyMeasurable (hu j)
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hv i).mul (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        AEStronglyMeasurable.mul ?_ (hv j))
    exact ((continuous_finsetProd _ fun _ _ => (h.lower _ _).1.continuous).mul
      (continuous_finsetProd _ fun _ _ => (h.upper _ _).1.continuous)).aestronglyMeasurable
  have hh : AEStronglyMeasurable (F.pullScalar w (tensorSize g u) s) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      ((he _ Complex.continuous_re).add (he _ Complex.continuous_im))
  exact hh.mono_ac (withDensity_absolutelyContinuous _ _)

theorem column_lengths (ha : Meas F w s a) :
    AEStronglyMeasurable (F.pullScalar w (columnSize g a) s) (F.chartArea g w s) := by
  have hh (i : Fin 2) : AEStronglyMeasurable
      (fun y => tensorSize g (a i) (F.X w (s,y)) ^ 2) (F.chartArea g w s) :=
    (continuous_id.pow 2).comp_aestronglyMeasurable (lengths h (ha i))
  exact Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ => hh i)

end Curvature.Initial.HorizontalCompletion
