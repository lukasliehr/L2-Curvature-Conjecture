import Curvature.Initial.ShellEquation.Equation

/-!
# Linear equations for the two angular variations on the shell

For `st:a19-angular-cap:collar`, the smooth fields below and the
equation are the open-set fields of the mixed derivative estimate.
The first equation is differentiated again before collecting terms
into its principal part, drift and scalar coefficient. Both crossed
terms therefore occur also for repeated angular directions.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellEquation
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip)
open Parabolic.Interior (Event D dt)
open Parabolic.Interior.Mixed (MatrixField principal drift)
open Local.Rotation (Index)
open Local (rotate)
open RotationCharts (Q)
open Strip (Uniform)
open Sobolev (axis directional)
open ShellAngular (family r v)
open OverlapCoefficients (Domain chartA chartF)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {η d CL CG : ℝ} {g k : Field} {i : Index} {l : Plane} {x : Event}

open ShellComposition (P variationP)

structure Differential (u : Event → ℝ) (A : MatrixField) (V : Event → Plane)
    (c F : Event → ℝ) : Prop where
  state : ContDiffOn ℝ ∞ u Ω
  matrix : ContDiffOn ℝ ∞ A Ω
  vector : ContDiffOn ℝ ∞ V Ω
  scalar : ContDiffOn ℝ ∞ c Ω
  source : ContDiffOn ℝ ∞ F Ω
  equation : ∀ x ∈ Ω, dt u x = principal A u x + drift V u x + c x * u x + F x

variable (U : Uniform η d CL CG g k) (i : Index) (hl : l ∈ Λ)
local notation "φ" => base U i l

include hl

theorem first_variation (j : Fin 2) :
    Variation (base U i) (v U i l j) l j :=
  ⟨smooth_base U i,hl,fun _ _ => rfl⟩

theorem second_variation (j m : Fin 2) :
    Variation (param j (base U i)) (ShellAngular.second U i l j m) l m :=
  ⟨(smooth_base U i).par j,hl,second_eq U i hl j m⟩

theorem first_equation (j : Fin 2) (hx : x ∈ Ω) :
    dt (v U i l j) x = variationP g k i l φ [] j (v U i l j) x := by
  have h := first_variation U i hl j
  refine (h.time hx).unique (h.rhs hx (smooth_chartA U i) (smooth_chartF U i) []) ?_
  filter_upwards [open_chart.mem_nhds hl] with y hy
  exact equation U i hy hx

theorem first (j : Fin 2) :
    Differential (v U i l j) (ShellComposition.principal g i l φ)
      (ShellComposition.drift g k i l φ) (ShellComposition.zeroth g k i l φ)
      (ShellComposition.first g k i l φ j) := by
  have ha := smooth_chartA U i
  have hf := smooth_chartF U i
  have hr := (smooth_base U i).event hl
  exact ⟨(first_variation U i hl j).smooth,
    ShellComposition.smooth_principal ha hl opened hr,
    ShellComposition.smooth_drift ha hf hl opened hr,
    ShellComposition.smooth_zeroth ha hf hl opened hr,
    ShellComposition.smooth_first ha hf hl opened hr j,
    fun x hx => (first_equation U i hl j hx).trans (reorder ..)⟩

theorem second_equation (j m : Fin 2) (hx : x ∈ Ω) :
    dt (ShellAngular.second U i l j m) x =
      principal (ShellComposition.principal g i l φ) (ShellAngular.second U i l j m) x +
      drift (ShellComposition.drift g k i l φ) (ShellAngular.second U i l j m) x +
      ShellComposition.zeroth g k i l φ x * ShellAngular.second U i l j m x +
      ShellComposition.second g k i l φ j m (v U i l j) (v U i l m) x := by
  have hw := second_variation U i hl j m
  have h := first_variation U i hl m
  refine (hw.time hx).unique ((h.rhs_second hx (smooth_chartA U i) (smooth_chartF U i) hw j).replace
    ?_) ?_
  · rw [reorder,ShellComposition.first,add_sub_cancel_right]
    rfl
  · filter_upwards [open_chart.mem_nhds hl] with y hy
    exact first_equation U i hy j hx

theorem second (j m : Fin 2) :
    Differential (ShellAngular.second U i l j m) (ShellComposition.principal g i l φ)
      (ShellComposition.drift g k i l φ) (ShellComposition.zeroth g k i l φ)
      (ShellComposition.second g k i l φ j m (v U i l j) (v U i l m)) := by
  have h := first U i hl j
  exact ⟨(second_variation U i hl j m).smooth,h.matrix,h.vector,h.scalar,
    ShellComposition.smooth_second (smooth_chartA U i) (smooth_chartF U i) hl opened
      ((smooth_base U i).event hl) j m h.state (first U i hl m).state,
    fun _ hx => second_equation U i hl j m hx⟩

end Curvature.Initial.ShellEquation
