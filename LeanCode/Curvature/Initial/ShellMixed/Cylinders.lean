import Curvature.Initial.ShellMixed.Bootstrap
import Curvature.Initial.ShellComposition

/-!
# Uniform constants on every shell cylinder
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


def firstBound (M : ℝ) := firstCost M (ShellComposition.constant P)

def secondBound (M : ℝ) :=
  secondCost M (ShellComposition.constant P) (ShellComposition.secondCost P (firstBound P M))

def bound (M : ℝ) :=
  total (OverlapSpatial.constant P) (firstBound P M) (secondBound P M)

theorem bound_one (M : ℝ) (n : ℕ) : 1 ≤ bound P M n := total_one ..

variable (hz : Cylinder (U.member (RotationCharts.Q i a)
      (RotationCharts.Q_spec i (RotationCharts.coords_inside i ha)).1).graph.solution.f (K P) D.d.η.toReal z) {M : ℝ}
    (hv : ∀ x ∈ Q z (ℓ/2), ∀ j, |v U i a j x| ≤ M*D.d.η.toReal ∧ ∀ l, |second U i a j l x| ≤ M*D.d.η.toReal)

include hp hs ha hz hv

theorem control : Control U i a z M (ShellComposition.constant P) := by
  have H := ShellComposition.controls P D hp hs U i ha (RotationCharts.Q_spec i (RotationCharts.coords_inside i ha)).1 hz
  have hu := (P.bounds (hs.trans (OverlapSpatial.threshold_mem P).2)).2.1
  refine ⟨⟨hp,hu⟩,RotationCharts.coords_inside i ha,hz.interior,
    ShellComposition.elliptic H,hv,?_⟩
  intro s x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ShellComposition.linear H _ s le_rfl x hx
  exact ⟨⟨h₁,h₂,h₃⟩,h₄⟩

theorem all {m n : ℕ} (hm : m ≤ n) :
    Restricted (iteratedFDeriv ℝ m (family U i).value (a,z)) (bound P M n * D.d.η.toReal) := by
  have hl := RotationCharts.coords_inside i ha
  have H := control P D hp hs U i ha hz hv
  have hc := ShellComposition.controls P D hp hs U i ha (RotationCharts.Q_spec i (RotationCharts.coords_inside i ha)).1 hz
  refine H.combine (D := OverlapSpatial.constant P)
    (L := ShellComposition.secondCost P (firstBound P M)) ?_ ?_ hm
  · intro s x hx
    change |jet s (fun y => r U i y a) x| ≤ _
    rw [ShellAngular.r_eq U i hl]
    exact OverlapSpatial.estimate P D hp hs U (RotationCharts.Q_spec i (RotationCharts.coords_inside i ha)).1 hz _ hx s le_rfl
  · intro j l
    exact ShellComposition.quadratic hc (ShellEquation.first U i hl j).state
      (ShellEquation.first U i hl l).state (H.first j) (H.first l) j l

end Curvature.Initial.ShellMixed
