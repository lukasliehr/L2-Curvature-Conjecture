import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Basic

/-!
# Antisymmetric differences on the plane

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). At a
fixed level, including either cap, the horizontal Hessian has
symmetric Cartesian entries. Only the errors in comparing it to
the covariant derivative array contribute to the difference.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form form_symm field Mat)
open Continuity (frame times box)
open Sobolev (axis)

set_option maxHeartbeats 450000

variable {F : Phase} {w : Sphere} {s : ℝ} {V : Ambient → Ambient}

theorem R_symm (hV : Regular (F.S w) V) (c : Ambient) (hs : s ∈ times 2)
    (i j : Fin 2) (y : Plane) :
    R F w V c s i j y = R F w V c s j i y := by
  let z := fun a => V (F.X w (s,a)) - c
  have hz : ContDiff ℝ ∞ z := (smooth_slice hV.smooth hs).sub contDiff_const
  have hd := (hz.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have he (a b : Fin 2) : R F w V c s a b y =
      fderiv ℝ (fderiv ℝ z) y (axis a) (axis b) :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval hd.hasFDerivAt (axis b)).fderiv (axis a)
  rw [he,he]
  exact (hz.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp) _ _

theorem J_difference (g : Field) (T : Ambient → AmbientTensor 0 2) (hV : Regular (F.S w) V)
    (c : Ambient) (hs : s ∈ times 2) (i j : Fin 2) (y : Plane) :
    let x := F.X w (s,y)
    let X := fun k => column F w s k y
    J F g w T x (X i) (X j) - J F g w T x (X j) (X i) =
      (R F w V c s j i y - J F g w T x (X j) (X i)) -
      (R F w V c s i j y - J F g w T x (X i) (X j)) := by
  rw [R_symm hV c hs i j]
  dsimp only
  abel

end Curvature.Initial.ForcedStrip.VectorTrace
