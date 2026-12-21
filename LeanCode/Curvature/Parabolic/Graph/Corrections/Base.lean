import Curvature.Parabolic.Graph.Solve
import Curvature.Parabolic.Graph.FamilyForcing
import Curvature.Parabolic.Graph.Translate.Forcing
import Curvature.Parabolic.Coefficients.Contraction
import Curvature.Parabolic.Graph.Primitive
import Curvature.Parabolic.SmoothGraph

/-!
# The translated geometric fixed point and its primitive

Proposition 20.19. Compare with the shifted zero-parameter
correction by the original energy norm. The resulting equality
holds at every time on the closed interval. This supplies the
translation hypothesis needed to recover all derivative orders.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction.Family
open Sobolev (Domain Hs)
open Energy (μ Times realZero realEquation Square)
open Coefficients (lap trace5 Q path5 lift6 CH)
open SmoothGraph (Curve)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 6144
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 430000
attribute [local instance 2500] correctionNorm
attribute [local instance 2000] HeatInverse.normedZero

variable {d : ℕ} (F : Family d)

theorem corrections :
    ∃ w, Solve.Solution (hT := F.T_pos) (s := 4) (d := 2) F.T_le F.P (F.force F.T_pos) w := by
  refine Solve.solve (hT := F.T_pos) (s := 4) (d := 2) (F := (F.force F.T_pos)) F.T_le F.open_P
    ⟨F.force_smooth F.T_pos,?_,?_⟩
  · intro p hp z hz
    exact (congrArg (fun u : Square F.T (H 4) => CH * ‖u‖) (F.force_eq F.T_pos hp z)).trans_le
      ((F.bounds hp).forcing_norm le_rfl hz)
  · intro p hp z hz z' hz'
    exact (congrArg₂ (fun u v : Square F.T (H 4) => CH * ‖u-v‖)
      (F.force_eq F.T_pos hp z) (F.force_eq F.T_pos hp z')).trans_le
        ((F.bounds hp).forcing_difference le_rfl hz hz')

def correction : Param d → F.Correction := F.corrections.choose

theorem solved : Solve.Solution (hT := F.T_pos) (s := 4) (d := 2) F.T_le F.P (F.force F.T_pos) F.correction := F.corrections.choose_spec

theorem correction_eq {p : Param d} (hp : p ∈ F.P) :
    Solve.S F.T_pos F.T_le 4 2 ((F.data_at hp).forcing (F.trace p) (F.correction p)) =
      F.correction p := by
  exact (congrArg (Solve.S F.T_pos F.T_le 4 2)
    (F.force_eq F.T_pos hp (F.correction p)).symm).trans (F.solved.fixed p hp)


end Curvature.Parabolic.Graph.Reduction.Family
