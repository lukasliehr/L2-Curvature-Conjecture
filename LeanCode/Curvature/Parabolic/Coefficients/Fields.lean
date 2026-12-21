import Curvature.Parabolic.HeatInverse
import Curvature.Parabolic.Coefficients.Bounds
import Curvature.Parabolic.Coefficients.TimeProduct
import Curvature.Parabolic.Coefficients.ProjectionMaps

/-!
# The two realizations used for graph substitution

For `sc:parabolic:geometric-reduction`, the continuous path supplies
the first jet. The square integrable lift supplies the two top spatial
derivatives. Their common order-five values agree almost everywhere.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square realZero path lift velocity)
open Composition (X Z)
open Sobolev (Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 120000

attribute [local instance 2000] HeatInverse.normedZero

variable {T : ℝ} {hT : 0 < T}

def path5 : realZero hT 4 2 →L[ℝ] C(Times T,H 5) :=
  pathMap hT (realLower (by norm_num : (4:ℝ) ≤ 4+1) 2 ℝ)
    (realLower (by norm_num : (4:ℝ)+1 ≤ 4+2) 2 ℝ)
    (realLower (by norm_num : (5:ℝ) ≤ 4+1) 2 ℝ)

def lift6 : realZero hT 4 2 →L[ℝ] Square T (H 6) :=
  liftMap hT (realLower (by norm_num : (4:ℝ) ≤ 4+1) 2 ℝ)
    (realLower (by norm_num : (4:ℝ)+1 ≤ 4+2) 2 ℝ)
    (realLower (by norm_num : (6:ℝ) ≤ 4+2) 2 ℝ)

end Curvature.Parabolic.Coefficients
