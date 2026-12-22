import Curvature.Initial.SelectedLog.Angular
import Curvature.Initial.SelectedLog.Directional

/-!
# Global bulk bounds for derivatives of the log lapse

The angular H¹ input is taken in Cartesian volume. The change to
metric volume is made once. The spatial gradient in the quadratic
term uses its fourth norm in the same metric volume.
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

private theorem combine (μ : Measure Ambient) {F G H : Ambient → ℝ} {a' b' : ℝ}
    (hG : Continuous G) (hH : Continuous H) (ha : 0 ≤ a') (hb : 0 ≤ b')
    (h : ∀ x, ‖F x‖ ≤ a' * G x + b' * H x) :
    eLpNorm F 2 μ ≤ ENNReal.ofReal a' * eLpNorm G 2 μ + ENNReal.ofReal b' * eLpNorm H 2 μ := by
  have hh := eLpNorm_add_le ((hG.aestronglyMeasurable (μ := μ)).const_smul a')
    (hH.aestronglyMeasurable.const_smul b') (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg ha,
    Real.enorm_of_nonneg hb] at hh
  exact (eLpNorm_mono fun x => (h x).trans (le_abs_self _)).trans hh

theorem hessian_norm (ha : ∀ x, 1/2 ≤ a x) :
    eLpNorm (mixed r w L) 2 (dV g) ≤
      ENNReal.ofReal 2 * eLpNorm (mixed r w a) 2 (dV g) +
      ENNReal.ofReal 4 * (eLpNorm T 4 (dV g)) ^ 2 := by
  have he : eLpNorm (fun x => T x ^ 2) 2 (dV g) = eLpNorm T 4 (dV g) ^ 2 := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := dV g) («p» := 2) T (by norm_num : (0:ℝ) < 2)
  rw [← he]
  refine combine _ (mixed_continuous r w) ((grad_continuous r w).pow 2)
    (by norm_num) (by norm_num) ?_
  intro x
  rw [Real.norm_of_nonneg (show 0 ≤ mixed r w L x from Real.sqrt_nonneg _)]
  exact mixed_le r w x (ha x)

open scoped RealInnerProductSpace
variable (hg : comparison g) (hflat : ∀ x : Ambient, 3/2 ≤ ‖x‖ → g x = 1)
    (haff : ∀ x : Ambient, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫)

include hg hflat haff

theorem angular_norm (ha : ∀ x, 1/2 ≤ a x) (hd : ∀ x, ‖da r w x‖ ≤ A*η) :
    eLpNorm (angular r w) 2 (dV g) ≤
      ENNReal.ofReal 48 * H1real (da r w) +
      ENNReal.ofReal (8*(A*η)) * eLpNorm T 2 (dV g) := by
  let G := fun x => ‖fderiv ℝ (da r w) x‖
  have hc : Continuous G := ((SelectedCartesian.da_smooth r w).continuous_fderiv (by simp)).norm
  have hp := (norm_nonneg _).trans (hd 0)
  have he : eLpNorm G 2 (dV g) ≤ ENNReal.ofReal 6 * H1real (da r w) := by
    unfold G
    rw [eLpNorm_norm]
    exact da_derivative r w hg hflat haff
  have hh (x : Ambient) : ‖angular r w x‖ ≤ 8 * G x + 8*(A*η)*T x := by
    rw [Real.norm_of_nonneg (show 0 ≤ angular r w x from Real.sqrt_nonneg _)]
    exact angular_le r w hg x (ha x) (hd x)
  refine (combine _ hc (grad_continuous r w) (by norm_num) (by positivity) hh).trans
    (add_le_add ((mul_le_mul_right he _).trans_eq ?_) le_rfl)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  norm_num

end Curvature.Initial.SelectedLog
