import Curvature.Initial.Annulus.Auxiliary.Geometric.Connection
import Curvature.Initial.Annulus.Auxiliary.Geometric.Frame

/-!
# The three geometric lengths

For `st:initial-defects:aux` compare the lengths in the actual
metric frame to a single nonnegative Cartesian majorant. Uniform
numerical factors suffice throughout the fixed ellipticity range.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Geometric
open Parabolic.Graph (Field Ambient)
open Parabolic.Continuation (Data)
open Continuity (ricciLength tensorLength derivativeLength)
open RicciCoordinates (field)
variable {g k : Field} (h : Data 1 (1/2) 2 g k)
include h

theorem ricci_norm (x : Ambient) : ‖ricciLength g x‖ ≤ 2000000 * majorant g k x := by
  rw [Real.norm_of_nonneg (show 0 ≤ ricciLength g x from Real.sqrt_nonneg _)]
  exact (two_bound h x (Chart.ricci (field g) x)
    (mul_nonneg (by norm_num) (nonneg g k x)) (ricci h x)).trans (by linarith [nonneg g k x])

theorem tensor_norm (x : Ambient) : ‖tensorLength g k x‖ ≤ 2000000 * majorant g k x := by
  rw [Real.norm_of_nonneg (show 0 ≤ tensorLength g k x from Real.sqrt_nonneg _)]
  refine (two_bound h x (field k x) (first_nonneg g k x) ?_).trans ?_
  · intro i j
    change |field k x (RicciCoordinates.axis i) (RicciCoordinates.axis j)| ≤ _
    rw [field,RicciCoordinates.form_axis]
    exact tensor_le _ _ _ _ _
  · unfold majorant
    linarith [first_nonneg g k x,second_nonneg g k x,mul_self_nonneg (first g k x)]

theorem derivative_norm_le (x : Ambient) :
    ‖derivativeLength g k x‖ ≤ 2000000 * majorant g k x := by
  rw [Real.norm_of_nonneg (show 0 ≤ derivativeLength g k x from Real.sqrt_nonneg _)]
  exact (three_bound h x (Chart.covDeriv (Chart.christoffel (field g))
    (Chart.covTwo (E := Ambient) ∘ field k) x) (mul_nonneg (by norm_num) (nonneg g k x))
      (covariant h x)).trans (by linarith [nonneg g k x])

end Curvature.Initial.Annulus.Auxiliary.Geometric
