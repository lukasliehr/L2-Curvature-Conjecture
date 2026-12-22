import Curvature.Einstein.BottomConstraints.Basic
import Curvature.Einstein.Spacetime

/-!
# Radii and affine comparison coordinates

Definitions 70.3 and 70.4 (`st:fm094-1:coefficient-input` and
`st:fd094-1:chart`). The centre and dyadic radius are kept separate.
The placement scales all four directions by the same positive factor.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector point spacePart)

def radius (j : ℕ) := (2:ℝ)^j

def annulus (R : ℝ) : Set SpatialVector := {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R}

def shell : Set SpatialVector := {x | 1/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4}

def buffer (R : ℝ) (i : ℕ) : Set SpatialVector :=
  {x | (40 + (i:ℝ))*R/64 ≤ ‖x‖ ∧ ‖x‖ ≤ (176 - (i:ℝ))*R/64}

def lengthScale (R : ℝ) := R/16

def placement (R : ℝ) (c : SpatialVector) (z : X) : X := point 0 c + lengthScale R • z

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem scale_pos {R : ℝ} (hR : 0 < R) : 0 < lengthScale R :=
  div_pos hR (by norm_num)

@[simp] theorem placement_time (R : ℝ) (c : SpatialVector) (z : X) :
    placement R c z 0 = lengthScale R * z 0 := by simp [placement]

@[simp] theorem placement_space (R : ℝ) (c : SpatialVector) (z : X) :
    spacePart (placement R c z) = c + lengthScale R • spacePart z := by
  ext i
  simp [spacePart,placement]

theorem placement_point (R : ℝ) (c : SpatialVector) (t : ℝ) (y : SpatialVector) :
    placement R c (point t y) = point (lengthScale R * t) (c + lengthScale R • y) := by
  rw [← Einstein.point_spacePart (placement R c (point t y))]
  simp only [placement_time,placement_space,Einstein.point_time,Einstein.spacePart_point]

theorem nested {R : ℝ} (hR : 0 ≤ R) :
    annulus R ⊆ buffer R 3 ∧ buffer R 3 ⊆ buffer R 1 ∧ buffer R 1 ⊆ buffer R 0 := by
  norm_num [annulus,buffer,subset_def]
  exact ⟨fun x h h' => ⟨by linarith, by linarith⟩,
    fun x h h' => ⟨by linarith, by linarith⟩,fun x h h' => ⟨by linarith, by linarith⟩⟩

end Curvature.Exterior
