import Curvature.Initial.ShellAngular.Combined
import Curvature.Initial.ShellAngular.Chart

/-!
# Base parameter estimates on the whole half-cylinder

Fix the original point only when defining the centre. Every
point of the closed half-cylinder lies on the open strip, and
its moving spatial point has norm less than two.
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


open Parabolic.Interior.Mixed (Word jet)
open AngularDecay.ArcChart (flat)

variable {η D CL CG : ℝ} {g k : Field} {K D₀ : ℝ} {z₀ : Event}
    {l : Plane} {w : Sphere}
    (M : ℝ) (hM : 1 ≤ M) (hK : 1 ≤ K) (hη : 0 < η) (hsmall : η ≤ 1)
    (U : Uniform η D CL CG g k) (B : Frame) (i : Index)
    (hl : l ∈ coords i) (hw : Local.Rotation.inverse i l = w.val)
    (hG : OverlapCylinder.Result (selectedHeight U i hl) (selectedSpeed U i hl) D₀ η)
    (hC : OverlapCylinder.Cylinder (selectedHeight U i hl) D₀ η z₀)
    (hA : Bounds (phase U B) w M η)
    (hsp : ∀ z ∈ Parabolic.Interior.Q z₀ (ℓ/2), ∀ j : Word, j.length ≤ 2 →
      |jet j (remainder (selectedHeight U i hl)) z| ≤ K * η)

include hM hK hη hsmall hw hG hC hA hsp

theorem estimate :
    ∀ z ∈ Parabolic.Interior.Q z₀ (ℓ/2), ∀ j : Fin 2,
      |v U i l j z| ≤ constant M K * η ∧
        ∀ k' : Fin 2, |second U i l j k' z| ≤ constant M K * η := by
  intro z hz j
  have he := OverlapCylinder.ell_pos
  have hz' := Parabolic.Interior.subset z₀ (by positivity : 0 ≤ ℓ/2)
    (by linarith : ℓ/2 ≤ ℓ) hz
  have hm := mul_nonneg (zero_le_one.trans hM) hη.le
  have hℓ := RotationCharts.coords_inside i hl
  have hp : ‖shifted (flat z) (r U i z) l‖ ≤ 2 := by
    have hu := (hC.evaluated hG hz').2.1.le
    rw [remainder,add_sub_cancel] at hu
    rw [shifted_eq U i hℓ]
    exact hu
  have hs := spatial U i B hl hw hG hA hm (hC.interior hz')
  have ht := parameter U i B hl hw hG hA hm (hC.interior hz') hp
  have hv : ∀ j : Word, j.length ≤ 2 →
      |jet j (fun z => r U i z l) z| ≤ K * η := by
    rw [r_eq U i hℓ]
    exact hsp z hz
  have hh (k' : Fin 2) := combined hM hK hη hsmall hs ht hv
    (Sobolev.norm_axis j) (Sobolev.norm_axis k')
  exact ⟨(hh j).1,fun k' => (hh k').2⟩

end Curvature.Initial.ShellAngular
