import Curvature.Parabolic.Graph.Corrections.Base

/-!
# Uniqueness under spatial translation

Transport the equation for the base point of the displacement
ball and use isometry in the zero-trace space.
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
set_option maxHeartbeats 480000
attribute [local instance 2500] correctionNorm
attribute [local instance 2000] HeatInverse.normedZero

variable {d : ℕ} (F : Family d)

theorem correction_unique {p : Param d} (hp : p ∈ F.P)
    (w : F.Correction) (hw : ‖w‖ ≤ 1)
    (he : Solve.S F.T_pos F.T_le 4 2 ((F.data_at hp).forcing (F.trace p) w) = w) :
    w = F.correction p :=
  F.solved.unique p hp w hw
    ((congrArg (Solve.S F.T_pos F.T_le 4 2) (F.force_eq F.T_pos hp w)).trans he)

theorem trace_shift (p : Param d) : F.trace p = realTranslate 6 p.2 ℝ (F.trace (p.1,0)) := by
  rw [F.trace_zero]
  rfl

theorem shifted {p : Param d} (hp : p ∈ F.P) :
    Translate.shifted p.2 (F.correction (p.1,0)) = F.correction p := by
  have hp₀ : (p.1,(0 : Plane)) ∈ F.P := ⟨hp.1,mem_ball_self zero_lt_one⟩
  let w := F.correction (p.1,0)
  let v := Translate.shifted p.2 w
  have hn : ‖v‖ ≤ 1 := (Translate.norm_shifted p.2 w).trans_le
    ((F.solved.bound _ hp₀).trans (by norm_num))
  have hh := (Solve.equation_iff F.T_le _ _).mpr (F.correction_eq hp₀)
  have he := Translate.heat (F.data_at hp₀) (F.data_at hp) p.2
    (F.A_shift p) (F.B_shift p) (F.trace (p.1,0)) hh
  have h₁ := (Solve.equation_iff F.T_le v _).mp he
  exact F.correction_unique hp v hn
    ((congrArg (fun u => Solve.S F.T_pos F.T_le 4 2 ((F.data_at hp).forcing u v))
      (F.trace_shift p)).trans h₁)


end Curvature.Parabolic.Graph.Reduction.Family
