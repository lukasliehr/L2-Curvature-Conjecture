import Curvature.Initial.Incoming.Basic
import Curvature.Initial.PrefixTilt.Basic
import Curvature.Initial.ConnectionTrace

/-!
# Graph perturbation and horizontal drift

Lemma `st:fd067-2:incoming`. The two component suprema are taken
on the entire closed prefix. Spatial derivatives use the square
sum of the Frobenius norms over the two planar input directions.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingCoefficients
open Parabolic.Graph (Field Ambient Plane Label Φ metric normal horizontal)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

def A (g : Field) (f : Label → ℝ) (w : Label) := (metric g f w)⁻¹ - 1
def B (g : Field) (f dt : Label → ℝ) (w : Label) := a g f dt w • horizontal (Parabolic.Graph.normal g f w)

def change (g : Field) (f : Label → ℝ) (w : Label) :=
  √(∑ i, ‖grad (fun y => A g f (w.1,y)) w.2 i‖^2)

def sup (b : ℝ) (g : Field) (f dt : Label → ℝ) :=
  ⨆ w ∈ box b, ‖A g f w‖ₑ + ‖B g f dt w‖ₑ

def fourth (u : Label → ℝ) (s : ℝ) := eLpNorm (fun y => u (s,y)) 4 volume

def slices (b : ℝ) (g : Field) (f : Label → ℝ) :=
  ⨆ s ∈ times b, fourth (change g f) s + fourth (gammaConnection g f) s

def total (b : ℝ) (g : Field) (f dt : Label → ℝ) :=
  sup b g f dt + slices b g f + eLpNorm (change g f) 4 (volume.restrict (box b)) +
    eLpNorm (gammaConnection g f) 4 (volume.restrict (box b))

structure Result (b d ε : ℝ) (g : Field) (f dt : Label → ℝ) (K : ℝ) : Prop where
  positive : 0 ≤ K * (d^2 * ε)
  bound : total b g f dt ≤ ENNReal.ofReal (K * (d^2 * ε))

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

namespace Result
variable {K : ℝ} (h : Result b d ε g f dt K)
include h

theorem point (w : Label) (hw : w ∈ box b) :
    ‖A g f w‖ + ‖B g f dt w‖ ≤ K * (d^2 * ε) := by
  rw [← ENNReal.ofReal_le_ofReal_iff h.positive,
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm]
  exact (le_iSup₂_of_le w hw le_rfl : _ ≤ sup b g f dt).trans
    (le_self_add.trans (le_self_add.trans (le_self_add.trans h.bound)))

theorem A_le (w : Label) (hw : w ∈ box b) : ‖A g f w‖ ≤ K * (d^2 * ε) :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (h.point w hw)

theorem B_le (w : Label) (hw : w ∈ box b) : ‖B g f dt w‖ ≤ K * (d^2 * ε) :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (h.point w hw)

theorem slice (s : ℝ) (hs : s ∈ times b) :
    fourth (change g f) s + fourth (gammaConnection g f) s ≤ ENNReal.ofReal (K * (d^2 * ε)) :=
  (le_iSup₂_of_le s hs le_rfl : _ ≤ slices b g f).trans
    (le_add_self.trans (le_self_add.trans (le_self_add.trans h.bound)))

theorem gradient : eLpNorm (change g f) 4 (volume.restrict (box b)) ≤
    ENNReal.ofReal (K * (d^2 * ε)) := le_add_self.trans (le_self_add.trans h.bound)

theorem connection : eLpNorm (gammaConnection g f) 4 (volume.restrict (box b)) ≤
    ENNReal.ofReal (K * (d^2 * ε)) := le_add_self.trans h.bound

end Result
end Curvature.Initial.IncomingCoefficients
