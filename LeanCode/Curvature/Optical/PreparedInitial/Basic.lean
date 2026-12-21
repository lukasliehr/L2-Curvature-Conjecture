import Curvature.Angular.CrossMap.Jacobian
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# A phase chart with the dual round norm

Proposition 29.19 (`sc:optical:prepared-initial`). The angular
derivative is taken at fixed spatial position. Use the differential
of inclusion to transport it to the real dual of the Euclidean
tangent plane. The spatial derivatives use the ordinary operator
norm at both orders.
-/

open Filter Set Manifold Module
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Sphere Space planeAt identifyPlane tangentIncl)

abbrev PhaseSpace (w : Sphere) := WithLp 2 (ℝ × (planeAt w →L[ℝ] ℝ))

def angular (u : Space × Sphere → ℝ) (w : Sphere) (x : Space) : planeAt w →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (fun v => u (x,v)) w).toLinearMap.comp
      (identifyPlane w).symm.toLinearMap)

def phaseMap (u : Space × Sphere → ℝ) (w : Sphere) (x : Space) : PhaseSpace w :=
  WithLp.toLp 2 (u (x,w),angular u w x)

def Dx (u : Space × Sphere → ℝ) (w : Sphere) (x : Space) : Space →L[ℝ] ℝ :=
  fderiv ℝ (fun y => u (y,w)) x

def Dxx (u : Space × Sphere → ℝ) (w : Sphere) (x : Space) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  fderiv ℝ (Dx u w) x

theorem angular_apply (u : Space × Sphere → ℝ) (w : Sphere) (x : Space)
    (v : TangentSpace (𝓡 2) w) :
    angular u w x (identifyPlane w v) = mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (fun z => u (x,z)) w v := by
  change mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (fun z => u (x,z)) w
    ((identifyPlane w).symm (identifyPlane w v)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem phaseMap_norm_sq (u : Space × Sphere → ℝ) (w : Sphere) (x : Space) :
    ‖phaseMap u w x‖^2 = ‖u (x,w)‖^2 + ‖angular u w x‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (phaseMap u w x)

end Curvature.Optical
