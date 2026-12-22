import Curvature.Initial.ShellMixed.Cylinders
import Curvature.Initial.ShellAngular
import Curvature.Initial.ShellInverse.Basic

/-!
# All mixed height derivatives at a shell centre, `st:a19-angular-cap:collar`
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellMixed
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Parabolic.Interior (Event Q Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet)
open Sobolev (directional axis)
open OverlapCylinder (ℓ ell_pos)
open Local.Rotation (Index)
open InverseJets (Target Slot space marked Restricted)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ShellEquation (Ω Λ base)
open ShellAngular (family r v second)
open Extension.Classical (Setup)
open Annulus (CutoffInput Parameters)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open OverlapCylinder (K Cylinder)

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    (P : Preparation p) (D : CutoffInput p) (hp : 0 < D.d.η.toReal)
    (hs : D.d.η.toReal ≤ OverlapSpatial.threshold P)
    (U : Strip.Uniform D.d.η.toReal P.D₀ P.CL P.CG D.g D.k)
    (i : Index) {a : Plane} {z : Event} (ha : a ∈ RotationCharts.coords i)


def constant (M : ℝ) :=
  bound P (ShellAngular.constant M (OverlapSpatial.constant P 2))

theorem constant_one (M : ℝ) (n : ℕ) : 1 ≤ constant P M n := bound_one ..

variable (B : Frame) {w : Sphere} {M : ℝ} (hM : 1 ≤ M)
    (hA : ShellAngular.Bounds (phase U B) w M D.d.η.toReal)
    (hw : Local.Rotation.inverse i a = w.val)

include hp hs ha hM hA hw

theorem at_cylinder (hz : Cylinder (ShellAngular.selectedHeight U i ha) (K P) D.d.η.toReal z)
    {m n : ℕ} (hm : m ≤ n) :
    Restricted (iteratedFDeriv ℝ m (family U i).value (a,z)) (constant P M n * D.d.η.toReal) :=
  all P D hp hs U i ha hz (ShellAngular.selected P D hp hs U B M hM i ha hw hz hA) hm

theorem at_shell {x : Ambient} (hx : x ∈ OverlapCylinder.shell) {m n : ℕ} (hm : m ≤ n) :
    Restricted (iteratedFDeriv ℝ m (family U i).value
      (a,OverlapCylinder.center (phase U B) w (RotationCharts.Q i a) x)) (constant P M n * D.d.η.toReal) := by
  have hQ := RotationCharts.Q_spec i (RotationCharts.coords_inside i ha)
  exact at_cylinder P D hp hs U i ha B hM hA hw
    (OverlapCylinder.cylinder P D (hs.trans (OverlapSpatial.cylinder_threshold P)) U B
      hQ.1 (hQ.2.2.trans hw) hx) hm

omit hw hA in
theorem at_angle
    (hA : ShellAngular.Bounds (phase U B) (ShellInverse.angle i a) M D.d.η.toReal)
    {x : Ambient} (hx : x ∈ OverlapCylinder.shell) {m n : ℕ} (hm : m ≤ n) :
    Restricted (iteratedFDeriv ℝ m (family U i).value
      (a,OverlapCylinder.center (phase U B) (ShellInverse.angle i a) (RotationCharts.Q i a) x))
      (constant P M n * D.d.η.toReal) :=
  at_shell P D hp hs U i ha B hM hA
    (ShellInverse.angle_val i (RotationCharts.coords_inside i ha)).symm hx hm

omit hp hs ha hA hw hM in
theorem uniform (M : ℝ) (hM : 1 ≤ M) :
    ∃ ηa ∈ Ioc (0:ℝ) P.threshold, ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
      ∀ (D : CutoffInput p) (_ : 0 < D.d.η.toReal) (_ : D.d.η.toReal ≤ ηa)
        (U : Strip.Uniform D.d.η.toReal P.D₀ P.CL P.CG D.g D.k) (B : Frame)
        (w : Sphere), ShellAngular.Bounds (phase U B) w M D.d.η.toReal →
        ∀ (i : Index) (a : Plane), a ∈ RotationCharts.coords i → Local.Rotation.inverse i a = w.val →
        ∀ x ∈ OverlapCylinder.shell, ∀ n m, m ≤ n →
          Restricted (iteratedFDeriv ℝ m (family U i).value
            (a,OverlapCylinder.center (phase U B) w (RotationCharts.Q i a) x))
            (C n * D.d.η.toReal) :=
  ⟨OverlapSpatial.threshold P,OverlapSpatial.threshold_mem P,constant P M,
    fun n => zero_lt_one.trans_le (constant_one P M n),fun D hp hs U B _ hA i _ ha hw _ hx _ _ =>
      at_shell P D hp hs U i ha B hM hA hw hx⟩

end Curvature.Initial.ShellMixed
