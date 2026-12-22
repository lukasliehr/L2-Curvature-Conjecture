import Curvature.Initial.ShellAngular.Chain
import Curvature.Parabolic.Interior.Mixed.Words

/-!
# From ordered label partials to a bilinear bound

The label norm is the product norm. Its three coordinate
functionals are contractions in this norm.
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


open Parabolic.Interior.Mixed (Letter Word jet direction)

def component (x : Label) : Letter → ℝ
  | none => x.1
  | some i => x.2 i

theorem component_le (x : Label) (j : Letter) : |component x j| ≤ ‖x‖ := by
  rw [Prod.norm_def]
  cases j with
  | none => exact le_max_left ..
  | some i => exact (PiLp.norm_apply_le x.2 i).trans (le_max_right ..)

theorem expansion (x : Label) : ∑ j : Letter, component x j • direction j = x := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [component,direction]
  simpa [component,direction] using Sobolev.sum_coord_axis x.2

theorem spatial_hessian_bound {f : Label → ℝ} {z : Label} {C : ℝ}
    (hf : ContDiffAt ℝ ∞ f z)
    (h : ∀ l : Word, l.length ≤ 2 → |jet l f z| ≤ C) (a b : Label) :
    |dd f z a b| ≤ 9 * C * ‖a‖ * ‖b‖ := by
  have hh (i j : Letter) : |dd f z (direction i) (direction j)| ≤ C := by
    rw [← derivative hf]
    exact h [i,j] le_rfl
  conv_lhs => rw [← expansion a,← expansion b]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  have hC := (abs_nonneg _).trans (hh none none)
  refine le_trans (b := ∑ _ : Letter, ∑ _ : Letter, ‖a‖ * (‖b‖ * C)) ?_ ?_
  · refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul,abs_mul,mul_left_comm]
    exact mul_le_mul (component_le a j) (mul_le_mul (component_le b i) (hh j i)
      (abs_nonneg _) (norm_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  simp [Letter]
  ring_nf
  exact le_rfl

end Curvature.Initial.ShellAngular
