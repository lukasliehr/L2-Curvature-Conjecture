import Curvature.Initial.ShellAngular.Parameter

/-!
# Bounds for pure parameter jets

First control the velocity of the moving point, then the part
of its acceleration which does not contain the second height jet.
All estimates are evaluated only at the given base parameter.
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

def speedCost (C M : ℝ) := 2*C + 6*C*M

def bendCost (C M : ℝ) := 2*C + 2*(6*C*M*C)

def spatialCost (K M : ℝ) := 2*(9*K)*(1+M)^2

def secondCost (K C M : ℝ) :=
  2 * ((spatialCost K M + 3*M)*speedCost C M ^ 2 + M * (bendCost C M + C))


namespace Parameter
variable {C s : ℝ} {T : Rotation} {p : Ambient} {f : Plane → ℝ} {l : Plane}
    (h : Parameter V x w m C s T p f l)
local notation "δ" => fderiv ℝ f l
local notation "J" => joint T p f
local notation "dJ" => fderiv ℝ (joint T p f) l
local notation "E₁" => fderiv ℝ (extension V) (x,w.val)
local notation "E₂" => dd (extension V) (x,w.val)

include h


theorem first_uniform {M : ℝ} (hm : m ≤ M) {a : Plane} (ha : ‖a‖ = 1) :
    |δ a| ≤ 6*C*M :=
  (h.first_bound ha).trans (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num) (zero_le_one.trans h.rotation.one)))

theorem speed_bound {M : ℝ} (hm : m ≤ M) {a : Plane} (ha : ‖a‖ = 1) :
    ‖(dJ a).1‖ ≤ speedCost C M ∧ ‖(dJ a).2‖ ≤ speedCost C M := by
  have hc := zero_le_one.trans h.rotation.one
  have hf := h.control.nonneg.trans hm
  rw [joint_first h.rotation h.smooth]
  constructor
  · change ‖(drift T p f l a).1 + δ a • w.val‖ ≤ _
    exact (norm_add_le ..).trans (add_le_add (h.drift_one ha) (by
      rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs]
      exact h.first_uniform hm ha))
  change ‖(drift T p f l a).2 + δ a • (0:Ambient)‖ ≤ _
  rw [smul_zero,add_zero]
  unfold speedCost
  exact (h.drift_two ha).trans (le_add_of_le_of_nonneg (by linarith only [hc]) (by positivity))

theorem bend_bound {M : ℝ} (hm : m ≤ M) {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖(bend T p f l a b).1‖ ≤ bendCost C M ∧ ‖(bend T p f l a b).2‖ ≤ C := by
  have hc := zero_le_one.trans h.rotation.one
  have hf := h.control.nonneg.trans hm
  have h₀ : ‖dd T l a b (shifted p f l)‖ ≤ 2*C :=
    (h.rotation.d_two ha hb _).trans ((mul_le_mul_of_nonneg_left h.size hc).trans_eq (mul_comm ..))
  have cross {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      ‖δ u • fderiv ℝ T l v (axis 2)‖ ≤ 6*C*M*C := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h.first_uniform hm hu) (h.drift_two hv) (norm_nonneg _) (by positivity)
  refine ⟨?_,(h.rotation.d_two ha hb (axis 2)).trans_eq (by rw [Sobolev.norm_axis,mul_one])⟩
  unfold bendCost
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add h₀ (cross ha hb))) (cross hb ha)).trans_eq (by ring))

theorem second_bound {M K : ℝ} (hm : m ≤ M)
    (hk : 0 ≤ K) (hX : ∀ a b : Ambient,
      |dd (extension V) (x,w.val) (a,0) (b,0)| ≤ K * ‖a‖ * ‖b‖)
    {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |dd f l a b| ≤ 2 * ((K + 3*m)*speedCost C M ^ 2 + m * (bendCost C M + C)) := by
  have hv := h.speed_bound hm ha
  have ht := h.speed_bound hm hb
  have hi := h.bend_bound hm ha hb
  have h₁ := h.control.DD_bound hk hX _ _ (h.tangent a) (h.tangent b) hv.1 hv.2 ht.1 ht.2
  have h₂ := (h.control.D_bound (bend T p f l a b).1 (bend T p f l a b).2).trans
    (mul_le_mul_of_nonneg_left (add_le_add hi.1 hi.2) h.control.nonneg)
  exact (h.divide (h.second a b)).trans (mul_le_mul_of_nonneg_left
    ((abs_add_le ..).trans (add_le_add h₁ h₂)) (by norm_num))

end Parameter
end Curvature.Initial.ShellAngular
