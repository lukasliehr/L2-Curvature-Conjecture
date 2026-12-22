import Curvature.Initial.ShellAngular.Motion
import Curvature.Initial.ShellAngular.Total

/-!
# Implicit equations of the first two parameter derivatives

The vertical term has the same coefficient in both identities.
The two terms with mixed derivatives enter by evaluating the
full second differential of the radial extension.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellAngular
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


open Coercivity (radial radial_unit)
open SelectedRound (extension)
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {V : Seed} {m : ℝ} {w : Sphere} {x : Ambient}

structure Parameter (V : Seed) (x : Ambient) (w : Sphere) (m C s : ℝ)
    (T : Rotation) (p : Ambient) (f : Plane → ℝ) (l : Plane) : Prop where
  control : Pointwise V x w m
  rotation : RotationAt T l w C
  smooth : ContDiffAt ℝ ∞ f l
  size : ‖shifted p f l‖ ≤ 2
  speed : s ∈ Icc (1/2:ℝ) 2
  lapse : 1 + Optical.Dx V w x w.val = s⁻¹
  value : joint T p f l = (x,w.val)
  relation : ∀ᶠ u in 𝓝 l, f u + extension V (joint T p f u) = 0

namespace Parameter
variable {C s : ℝ} {T : Rotation} {p : Ambient} {f : Plane → ℝ} {l : Plane}
    (h : Parameter V x w m C s T p f l)
local notation "δ" => fderiv ℝ f l
local notation "J" => joint T p f
local notation "dJ" => fderiv ℝ (joint T p f) l
local notation "E₁" => fderiv ℝ (extension V) (x,w.val)
local notation "E₂" => dd (extension V) (x,w.val)

include h


theorem extended : ContDiffAt ℝ ∞ (extension V) (J l) := by
  rw [h.value]
  exact h.control.extended

theorem first (a : Plane) :
    s⁻¹ * δ a = -E₁ (drift T p f l a) := by
  have hh := implicit_first h.smooth (smooth_joint h.rotation h.smooth p) h.extended h.relation a
  rw [h.value,joint_first h.rotation h.smooth,map_add,map_smul,smul_eq_mul,h.control.DX] at hh
  rw [← h.lapse]
  linarith only [hh]

theorem second (a b : Plane) :
    s⁻¹ * dd f l a b = -(E₂ (dJ a) (dJ b) + E₁ (bend T p f l a b)) := by
  have hh := implicit_second h.smooth (smooth_joint h.rotation h.smooth p) h.extended h.relation a b
  rw [h.value,joint_second h.rotation h.smooth,map_add,map_smul,smul_eq_mul,h.control.DX] at hh
  rw [← h.lapse]
  linarith only [hh]

theorem divide {u v : ℝ} (he : s⁻¹ * u = -v) : |u| ≤ 2 * |v| := by
  have hs : 0 < s := (by norm_num : (0:ℝ) < 1/2).trans_le h.speed.1
  have hh := congrArg (s * ·) he
  rw [mul_inv_cancel_left₀ hs.ne'] at hh
  rw [hh,abs_mul,abs_of_pos hs,abs_neg]
  exact mul_le_mul_of_nonneg_right h.speed.2 (abs_nonneg _)

theorem drift_one {a : Plane} (ha : ‖a‖ = 1) :
    ‖(drift T p f l a).1‖ ≤ 2*C :=
  (h.rotation.d_one ha _).trans ((mul_le_mul_of_nonneg_left h.size
    (zero_le_one.trans h.rotation.one)).trans_eq (mul_comm ..))

theorem drift_two {a : Plane} (ha : ‖a‖ = 1) :
    ‖(drift T p f l a).2‖ ≤ C :=
  (h.rotation.d_one ha (axis 2)).trans_eq (by rw [Sobolev.norm_axis,mul_one])

theorem first_bound {a : Plane} (ha : ‖a‖ = 1) : |δ a| ≤ 6*C*m := by
  refine (h.divide (h.first a)).trans (mul_le_mul_of_nonneg_left ?_
    (by norm_num : (0:ℝ) ≤ 2) |>.trans_eq (show 2*(m*(2*C+C)) = 6*C*m by ring))
  exact (h.control.D_bound _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (h.drift_one ha) (h.drift_two ha)) h.control.nonneg)

theorem tangent (a : Plane) : (dJ a).2 ∈ planeAt w := by
  rw [joint_first h.rotation h.smooth]
  simpa only [drift,Prod.snd_add,Prod.smul_snd,smul_zero,add_zero] using h.rotation.tangent a

end Parameter
end Curvature.Initial.ShellAngular
