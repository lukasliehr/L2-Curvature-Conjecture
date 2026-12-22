import Curvature.Initial.SelectedLog.Integrate

/-!
# Log-lapse estimates on the full auxiliary space

Final bulk terms of `st:fd089-2:selected-graphs`. The pointwise
lower bound on the lapse and the four norm inputs suffice, with
no further smallness condition beyond η ≤ 1.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedLog
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open ShellPointwise (gradLength)
open SelectedCartesian (da)
open Continuity (frame dV)
open Annulus.Defects (comparison)
open DiagonalCaps (H1real)
open ForcedStrip.VectorTrace.Elliptic (frame_sq form_le linear_le)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Inversion.Seed} (r : Bounds.Regular g u) (w : Sphere)
    {A B C η : ℝ}

local notation "M" => r.cartesian
local notation "p" => r.phase w
local notation "a" => r.a w
local notation "L" => Double.Phase.logA (r.phase w)
local notation "T" => gradLength r a

structure Result {g : Field} {u : Inversion.Seed} (r : Bounds.Regular g u)
    (w : Sphere) (C η : ℝ) : Prop where
  gradient_two : eLpNorm (gradLength r (r.phase w).logA) 2 (dV g) ≤ ENNReal.ofReal (C * η)
  gradient_four : eLpNorm (gradLength r (r.phase w).logA) 4 (dV g) ≤ ENNReal.ofReal (C * η)
  hessian : eLpNorm (mixed r w (r.phase w).logA) 2 (dV g) ≤ ENNReal.ofReal (C * η)
  directional : eLpNorm ((r.phase w).realSize (r.phase w).logA) 2 (dV g) ≤ ENNReal.ofReal (C * η)
  angular_two : eLpNorm (angular r w) 2 (dV g) ≤ ENNReal.ofReal (C * η)

def cost (A B C : ℝ) := 2*C + 4*C^2 + 48*B + 8*A*C

theorem cost_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ cost A B C := by unfold cost; positivity

open scoped RealInnerProductSpace
variable (hg : comparison g) (hflat : ∀ x : Ambient, 3/2 ≤ ‖x‖ → g x = 1)
    (haff : ∀ x : Ambient, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫)

include hg hflat haff

theorem estimates (he : η ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : ∀ x, 1/2 ≤ a x) (hd : ∀ x, ‖da r w x‖ ≤ A*η)
    (hda : H1real (da r w) ≤ ENNReal.ofReal (B*η))
    (hgrad2 : eLpNorm T 2 (dV g) ≤ ENNReal.ofReal (C*η))
    (hgrad4 : eLpNorm T 4 (dV g) ≤ ENNReal.ofReal (C*η))
    (hmix : eLpNorm (mixed r w a) 2 (dV g) ≤ ENNReal.ofReal (C*η)) :
    Result r w (cost A B C) η := by
  have hp := he.1
  have hs : η^2 ≤ η := by rw [sq]; exact mul_le_of_le_one_left hp he.2
  have hh : ENNReal.ofReal 2 * ENNReal.ofReal (C*η) ≤ ENNReal.ofReal (cost A B C * η) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hp)
    unfold cost
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have hm : eLpNorm (mixed r w L) 2 (dV g) ≤ ENNReal.ofReal (cost A B C * η) := by
    refine (hessian_norm r w ha).trans ((add_le_add (mul_le_mul_right hmix _)
      (mul_le_mul_right (ENNReal.pow_le_pow_left hgrad4) _)).trans ?_)
    rw [← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg C),
      mul_nonneg hB hp,mul_nonneg (mul_nonneg hA hC) hp]
  refine ⟨(grad_norm r w _ 2 ha).trans ((mul_le_mul_right hgrad2 _).trans hh),
    (grad_norm r w _ 4 ha).trans ((mul_le_mul_right hgrad4 _).trans hh),hm,
    (real_norm r w _).trans hm,?_⟩
  refine (angular_norm r w hg hflat haff ha hd).trans
    ((add_le_add (mul_le_mul_right hda _) (mul_le_mul_right hgrad2 _)).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 48),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*(A*η)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hA hC),
    mul_nonneg hC hp,mul_nonneg (sq_nonneg C) hp]

end Curvature.Initial.SelectedLog
