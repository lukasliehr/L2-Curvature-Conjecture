import Curvature.ScalarRegion.Energy.Integrals

/-!
# Restricting the scalar graph input

Lemmas 124.7 and 130.7 (`st:fm187-1:cut-energy`,
`st:fm195-2:strip-energy`). The graph normal and the intrinsic
gradient are unchanged on restriction. The full graph can have
infinite input.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.ScalarRegion.Field
open Energy

variable {R : CutData} {K : Type*} [Fintype K] (Z : Field R K)

def fullI :=
  rootSize R.graphVolume Z.values +
  rootSize R.graphVolume Z.tangential +
  rootSize R.graphVolume Z.transverse

theorem I_le_fullI : Z.I ≤ Z.fullI :=
  add_le_add (add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
    (eLpNorm_mono_measure _ Measure.restrict_le_self))
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

end Curvature.ScalarRegion.Field
