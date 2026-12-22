import Curvature.Initial.SelectedLog.Basic
import Curvature.Initial.DiagonalCaps.Exterior
import Curvature.Initial.PacketSobolev.Partial
import Curvature.Initial.SelectedCartesian.Smooth

/-!
# Lapse values and angular variations in the flat exterior

Use the closed exterior, including its boundary. The angular
derivative vanishes there because the lapse is identically one
as a function of the direction.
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

open scoped RealInnerProductSpace
variable (hg : comparison g) (hflat : ∀ x : Ambient, 3/2 ≤ ‖x‖ → g x = 1)
    (haff : ∀ x : Ambient, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫)

include hg hflat haff

theorem exterior {x : Ambient} (hx : 3/2 ≤ ‖x‖) : a x = 1 := by
  let G : DiagonalCaps.Geometry := ⟨3/2,by norm_num,g,u,r.metric.smooth.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),r.metric.positive,hg,
    r.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4),fun w x => r.regular x w,
    hflat,fun w x ht => haff x ht w⟩
  exact G.a_exterior w hx

theorem da_zero {x : Ambient} (hx : 3/2 ≤ ‖x‖) : da r w x = 0 := by
  have he : (fun z => r.a z x) = fun _ => 1 :=
    funext fun z => exterior r z hg hflat haff hx
  apply PiLp.ext
  intro i
  rw [SelectedCartesian.da_apply,he,AngularChain.d]
  simp [Function.comp_def]

theorem compact_da : HasCompactSupport (da r w) :=
  PacketSobolev.supported fun _ hx => da_zero r w hg hflat haff hx

theorem compact_lapse : HasCompactSupport (fun x => a x - 1) :=
  PacketSobolev.supported fun _ hx => sub_eq_zero.mpr (exterior r w hg hflat haff hx)

theorem da_derivative :
    eLpNorm (fderiv ℝ (da r w)) 2 (dV g) ≤
      ENNReal.ofReal 6 * H1real (da r w) := by
  have hh := PacketSobolev.derivative_two (SelectedCartesian.da_smooth r w)
    (compact_da r w hg hflat haff)
  refine (AuxiliaryMetric.compare r.metric hg (fderiv ℝ (da r w)) 2).2.trans ?_
  have ht : (2:ℝ)^(3/(2*(2:ℝ≥0∞).toReal)) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) hh).trans_eq ?_
  rw [← mul_assoc]
  norm_num

end Curvature.Initial.SelectedLog
