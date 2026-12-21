import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Frame
import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Magnitude
import Curvature.Initial.ForcedStrip.LapseMultipliers.Continuity

/-!
# Continuity of tangential tensor norms

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). All
covariant slots use the original Cartesian frame before measuring
with the pointwise metric.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form Mat coord)
open Sobolev (axis)

variable {P : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum P CL ε g k F) {r t : ℕ} {T : Ambient → AmbientTensor r t}
    (hT : Regular (F.S w) T)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
include H hT

theorem smooth_tensorD_along {Y : Ambient → Ambient} (hY : ContDiffOn ℝ ∞ Y (F.S w)) :
    ContDiffOn ℝ ∞ (fun x => F.tensorD g w T x (Y x)) (F.S w) := by
  have hc := ((H.ambient.joint_connection F).restrict w).smooth.clm_apply hY
  have hg (i j : Fin 3) : ContDiffOn ℝ ∞ (fun x => Tensor.frameMatrix
      (RicciCoordinates.basis 3) (Chart.christoffel (field g) x (Y x)) i j) (F.S w) := by
    simp only [Tensor.frameMatrix_apply,Module.Basis.dualBasis_apply,RicciCoordinates.basis_repr]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hc.clm_apply contDiffOn_const)
  have he (I : Slot r t) : ContDiffOn ℝ ∞ (fun x => T x I) (F.S w) :=
    (EuclideanSpace.proj (𝕜 := ℝ) I).contDiff.comp_contDiffOn hT.smooth
  apply (contDiffOn_piLp 2).mpr
  intro i
  simp only [Phase.tensorD,array,WithLp.ofLp_toLp,Tensor.covar_apply,entries,Matrix.of_apply]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
    ((hT.differential (F.unique w)).smooth.clm_apply hY)).add
    (ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
      (hg _ _).mul (he _))).sub
    (ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
      (hg _ _).mul (he _))

theorem tensorP_continuous : ContinuousOn (F.tensorPLength g w T) (F.S w) :=
  (continuousOn_finsetSum _ fun i _ =>
    (magnitude_continuous_of_smooth H (smooth_tensorD_along H hT (smooth_leafFrame H w i))).pow 2).sqrt

end Curvature.Initial.ForcedStrip.VectorTrace
