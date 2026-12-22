import Curvature.Initial.RowBulk.Fixed
import Curvature.Initial.RowMultiplier.Kernel
import Curvature.Initial.RowDecomposition.Bounds

/-!
# Measurability of each inserted wave

Insert the Borel angular polynomial after applying the conjugation
on the appropriate wave. The spectral integral is in the actual
bounded spectral domain of that side.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowBulk
open Angular (Sphere Space σ)
open StructuredSymbol (Pair)
open RowDecomposition (Term Bulk FieldFn coefficient bulk bulkSize ratio qBound)
open CapIncrements (evaluate)
open Differentiate (normalization unit)
open Parabolic.Graph (Ambient)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Pair} {C M : ℝ} {Q : Rows.Value} {f g : FieldFn}

open RowRadial (ray pulse)
open RowMultiplier (ray_measurable pulse_measurable)

variable (P : Pair) (hq : Rows.Polynomial Q) (u : P.pair.left.inputs) (v : P.pair.right.inputs)
local notation "L" => P.pair.left
local notation "R" => P.pair.right

include hq

theorem left_measurable (j : ℕ) (z : Sphere) :
    Measurable (RowMultiplier.left P Q u v j z) := by
  have ha : Measurable (fun y : Space × Space => evaluate Q P y.1 one_pos one_pos (unit y.2) z) :=
    (RowDecomposition.q_measurable P hq).comp (f := fun y : Space × Space => (y.1,unit y.2,z))
      (measurable_fst.prodMk ((Differentiate.unit_measurable.comp measurable_snd).prodMk
        measurable_const))
  have hb : Measurable (fun y : Space × Space => bulk P .left j (unit y.2) y.1) :=
    (RowDecomposition.bulk_bounded P .left j).measurable.comp
      (f := fun y : Space × Space => (y.1,unit y.2)) (measurable_fst.prodMk (Differentiate.unit_measurable.comp measurable_snd))
  have hh := (pulse_measurable P L u).mul (ha.mul hb)
  exact (Complex.conjCLE.continuous.measurable.comp (ray_measurable P R v z)).mul
    (hh.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (L).spectral)).measurable

theorem right_measurable (j : ℕ) (w : Sphere) :
    Measurable (RowMultiplier.right P Q u v j w) := by
  have ha : Measurable (fun y : Space × Space => evaluate Q P y.1 one_pos one_pos w (unit y.2)) :=
    (RowDecomposition.q_measurable P hq).comp (f := fun y : Space × Space => (y.1,w,unit y.2))
      (measurable_fst.prodMk (measurable_const.prodMk
        (Differentiate.unit_measurable.comp measurable_snd)))
  have hb : Measurable (fun y : Space × Space => bulk P .right j (unit y.2) y.1) :=
    (RowDecomposition.bulk_bounded P .right j).measurable.comp
      (f := fun y : Space × Space => (y.1,unit y.2)) (measurable_fst.prodMk (Differentiate.unit_measurable.comp measurable_snd))
  have hh := (Complex.conjCLE.continuous.measurable.comp (pulse_measurable P R v)).mul (ha.mul hb)
  exact (ray_measurable P L u w).mul
    (hh.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (R).spectral)).measurable

end Curvature.Initial.RowBulk
