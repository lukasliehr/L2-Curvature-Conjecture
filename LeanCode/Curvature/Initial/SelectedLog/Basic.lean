import Curvature.Initial.DiagonalNormal
import Curvature.Initial.ShellPointwise.Basic
import Curvature.Initial.ForcedStrip.LapseMultipliers.Derivative
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm

/-!
# Log lapse and its first derivative

For `st:fd089-2:selected-graphs`, the mixed norm is the Hilbert
norm after projecting only the first Hessian slot. The angular
derivative uses the fixed orthonormal round frame. All gradient
bounds hold for arbitrary measures, including actual leaf area.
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

def mixed (f : Ambient → ℝ) (x : Ambient) :=
  Continuity.norm₂ (g x) (fun v z => r.cartesian.hess f x (r.project w x v) z)

def angular (x : Ambient) :=
  √(∑ i, gradLength r (fun y => AngularChain.d
    (fun z => (r.phase z).logA y) w (CapArea.frame w i)) x ^ 2)

theorem a_pos (x : Ambient) : 0 < a x := (p).a_pos (mem_univ x)

theorem a_smooth : ContDiff ℝ 2 a := contDiffOn_univ.mp (p).a_regular

theorem log_smooth : ContDiff ℝ 2 L :=
  (a_smooth r w).log fun x => (a_pos r w x).ne'

theorem inv_le {x : Ambient} (ha : 1/2 ≤ a x) : (a x)⁻¹ ≤ 2 :=
  (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) ha).trans (by norm_num)

theorem grad_log (x : Ambient) :
    r.cartesian.grad L x = (a x)⁻¹ • r.cartesian.grad a x := by
  apply (r.cartesian.invertible (mem_univ x)).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [map_smul,smul_apply,smul_eq_mul,r.cartesian.gradient_pair (mem_univ x),
    r.cartesian.gradient_pair (mem_univ x),(p).logA_derivative (mem_univ x)]

theorem grad_eq (x : Ambient) :
    gradLength r L x = (a x)⁻¹ * T x := by
  unfold gradLength Double.Metric.length
  rw [grad_log,ForcedStrip.LapseMultipliers.length_smul (r.cartesian.positive x (mem_univ x)),
    abs_of_pos (inv_pos.mpr (a_pos r w x))]

theorem grad_le (x : Ambient) (ha : 1/2 ≤ a x) :
    gradLength r L x ≤ 2 * T x :=
  (grad_eq r w x).trans_le (mul_le_mul_of_nonneg_right (inv_le r w ha) (Real.sqrt_nonneg _))

theorem grad_norm (μ : Measure Ambient) (q : ℝ≥0∞) (ha : ∀ x, 1/2 ≤ a x) :
    eLpNorm (gradLength r L) q μ ≤ ENNReal.ofReal 2 * eLpNorm T q μ := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ gradLength r L x from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ T x from Real.sqrt_nonneg _)]
  exact grad_le r w x (ha x)

end Curvature.Initial.SelectedLog
