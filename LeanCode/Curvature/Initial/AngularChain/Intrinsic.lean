import Curvature.Initial.AngularChain.Covariant
import Curvature.Initial.RoundConnection

/-!
# Intrinsic description of the angular Hessian

Lemma 49.4 (`st:fm062-1:angular-chain`). The projected correction
in `covariant` is the action of the round Levi-Civita connection on
the vector field used in the second slot.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.AngularChain

open Angular (Sphere Space ChartPlane identifyPlane)
open RoundConnection (cartesian cartesian_smooth cartesian_tangent)
open Coarea.Polar (round_riemannian)

local notation "I" => (𝓡 2)
local notation "R" => round_riemannian.toSmoothMetric

theorem intrinsic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Sphere → E} {w : Sphere} (hz : ContMDiffAt I 𝓘(ℝ,E) ∞ z w)
    {Y : TangentField ChartPlane Sphere} (hY : ContMDiffAt I (I).tangent ∞ (T% Y) w)
    (u : TangentSpace I w) :
    H z w (identifyPlane w u) (identifyPlane w (Y w)) =
      (show E from mfderiv I 𝓘(ℝ,E) (fun q => d z q (identifyPlane q (Y q))) w u) -
        d z w (identifyPlane w ((R).vectorDerivative Y w u)) := by
  rw [RoundConnection.projected (hY.mdifferentiableAt (by simp))]
  exact covariant hz (cartesian_smooth hY) (.of_forall (cartesian_tangent Y)) u _ rfl

end Curvature.Initial.AngularChain
