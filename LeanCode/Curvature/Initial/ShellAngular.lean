import Curvature.Initial.ShellAngular.Cylinder
import Curvature.Initial.OverlapSpatial

/-!
# Angular height variations on the selected shell

First half of `st:a19-angular-cap:collar`. Apply the spatial
estimate at order two only, using the same threshold that
works at every order and the actual uniform height family.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellAngular
open Continuity (times box)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event)
open OverlapCylinder (ℓ)
open Extension.Classical (Matrix3)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open ForcedStrip (Phase)
open SelectedAngular (Seed pointSize hessian mixed secondSize mixedSize)
open CutoffData (R)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open OverlapCylinder (Cylinder center shell)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {l : Plane} {w : Sphere} {z₀ : Event} {x : Ambient}
    (P : Preparation p) (d : CutoffInput p) (hpos : 0 < d.d.η.toReal)
    (hs : d.d.η.toReal ≤ OverlapSpatial.threshold P)
    (U : Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k)
    (B : Frame) (M : ℝ) (hM : 1 ≤ M) (i : Index)
    (hl : l ∈ coords i) (hw : Local.Rotation.inverse i l = w.val)
local notation "η" => d.d.η.toReal
local notation "K" => OverlapSpatial.constant P 2
include hpos hs hM hw

theorem selected
    (hC : Cylinder (selectedHeight U i hl) (OverlapCylinder.K P) η z₀)
    (hA : Bounds (phase U B) w M η) :
    ∀ z ∈ Parabolic.Interior.Q z₀ (ℓ/2), ∀ j : Fin 2,
      |v U i l j z| ≤ constant M K * η ∧
        ∀ k' : Fin 2, |second U i l j k' z| ≤ constant M K * η := by
  have hδ := hs.trans (OverlapSpatial.cylinder_threshold P)
  have he : η ≤ 1 :=
    (le_mul_of_one_le_left hpos.le (OverlapCylinder.K_one P)).trans
      ((OverlapCylinder.small P hδ).trans (by norm_num))
  have hQ := (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1
  exact estimate M hM (OverlapSpatial.constant_one P 2) hpos he U B i hl hw
    (OverlapCylinder.estimate P d hδ U hQ) hC hA
    (fun _ hz => OverlapSpatial.estimate P d hpos hs U hQ hC 2 hz)

include hl in
theorem shell_bound (hx : x ∈ shell) (hA : Bounds (phase U B) w M η) :
    ∀ z ∈ Parabolic.Interior.Q (center (phase U B) w (Q i l) x) (ℓ/2), ∀ j : Fin 2,
      |v U i l j z| ≤ constant M K * η ∧
        ∀ k' : Fin 2, |second U i l j k' z| ≤ constant M K * η := by
  have hQ := RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)
  exact selected P d hpos hs U B M hM i hl hw
    (OverlapCylinder.cylinder P d (hs.trans (OverlapSpatial.cylinder_threshold P))
      U B hQ.1 (hQ.2.2.trans hw) hx) hA

end Curvature.Initial.ShellAngular
