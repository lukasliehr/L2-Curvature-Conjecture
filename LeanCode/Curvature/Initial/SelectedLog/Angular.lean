import Curvature.Initial.SelectedLog.Hessian
import Curvature.Initial.SelectedLog.Exterior
import Curvature.Initial.SelectedCartesian.Sphere

/-!
# Spatial derivative of the angular log lapse

Use the fixed round orthonormal frame throughout differentiation
in space. The derivative of the reciprocal contributes a product
of the pointwise angular lapse and the spatial gradient.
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

open AngularChain (d)
open SelectedCartesian (da_smooth angular_a)
open ForcedStrip.LapseMultipliers (length_sq)

def variation (i : Fin 2) (x : Ambient) :=
  d (fun z => (r.phase z).logA x) w (CapArea.frame w i)

theorem angular_log (i : Fin 2) (x : Ambient) :
    variation r w i x = (a x)⁻¹ * da r w x i := by
  have he := AngularChain.extension (angular_a r x w)
  have ha := (a_pos r w x).ne'
  have hn : (fun z => r.a z x) (Coercivity.radial w.val) ≠ 0 := by
    rwa [Coercivity.radial_unit]
  have hd := (Real.hasDerivAt_log hn).comp_hasFDerivAt w.val
    (he.differentiableAt (by simp)).hasFDerivAt
  have ht := DFunLike.congr_fun hd.fderiv (CapArea.frame w i).val
  rw [Coercivity.radial_unit] at ht
  exact ht

theorem angular_derivative (i : Fin 2) (x v : Ambient) :
    fderiv ℝ (variation r w i) x v =
      (a x)⁻¹ * (fderiv ℝ (da r w) x v) i -
      (a x)⁻¹^2 * fderiv ℝ a x v * da r w x i := by
  let P := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hd := P.hasFDerivAt.comp x ((da_smooth r w).differentiable (by simp) x).hasFDerivAt
  rw [funext (angular_log r w i)]
  change fderiv ℝ (fun y => (a y)⁻¹ * (P ∘ da r w) y) x v = _
  rw [inv_mul r w x (P ∘ da r w) hd.differentiableAt,hd.fderiv]
  rfl

theorem angular_point (hg : comparison g) (x : Ambient) (ha : 1/2 ≤ a x)
    (v : Ambient) (i : Fin 2) :
    |fderiv ℝ (variation r w i) x v| ≤
      (4 * ‖fderiv ℝ (da r w) x‖ + 4 * ‖da r w x‖ * T x) * Continuity.length (g x) v := by
  have hi := inv_le r w ha
  have hp := inv_pos.mpr (a_pos r w x)
  have he : (a x)⁻¹^2 ≤ 4 := (pow_le_pow_left₀ hp.le hi 2).trans_eq (by norm_num)
  have hv := LapseCoefficients.euclidean (hg x) v
  have hd : |fderiv ℝ a x v| ≤ T x * Continuity.length (g x) v := by
    rw [← r.cartesian.gradient_pair (mem_univ x)]
    exact form_le (r.metric.positive x) _ _
  have hb : |(fderiv ℝ (da r w) x v) i| ≤
      ‖fderiv ℝ (da r w) x‖ * (2 * Continuity.length (g x) v) :=
    (PiLp.norm_apply_le _ _).trans (((fderiv ℝ (da r w) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
  rw [angular_derivative]
  refine (abs_sub ..).trans ?_
  simp only [abs_mul,abs_of_pos hp,abs_of_nonneg (sq_nonneg ((a x)⁻¹))]
  exact (add_le_add (mul_le_mul hi hb (abs_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul he hd (abs_nonneg _) (by norm_num)) ((PiLp.norm_apply_le (da r w x) i) : |da r w x i| ≤ ‖da r w x‖)
      (abs_nonneg _) (by have : 0 ≤ T x := Real.sqrt_nonneg _
                         have : 0 ≤ Continuity.length (g x) v := Real.sqrt_nonneg _
                         positivity))).trans_eq (by ring)

theorem angular_entry (hg : comparison g) (x : Ambient) (ha : 1/2 ≤ a x) (i : Fin 2) :
    gradLength r (variation r w i) x ≤
      4 * ‖fderiv ℝ (da r w) x‖ + 4 * ‖da r w x‖ * T x := by
  have ht : 0 ≤ T x := Real.sqrt_nonneg _
  let Y := r.cartesian.grad (variation r w i) x
  have hy : 0 ≤ Continuity.length (g x) Y := Real.sqrt_nonneg _
  rcases hy.eq_or_lt with h|h
  · exact h.symm.trans_le (by positivity)
  have he := angular_point r w hg x ha Y i
  rw [← r.cartesian.gradient_pair (mem_univ x)] at he
  refine le_of_mul_le_mul_right ?_ h
  change Continuity.length (g x) Y * Continuity.length (g x) Y ≤ _
  rw [← sq,length_sq (r.metric.positive x)]
  exact (le_abs_self _).trans he

theorem angular_le (hg : comparison g) (x : Ambient) (ha : 1/2 ≤ a x)
    (hd : ‖da r w x‖ ≤ A*η) :
    angular r w x ≤ 8 * ‖fderiv ℝ (da r w) x‖ + 8 * (A*η) * T x := by
  have hf (i : Fin 2) : 0 ≤ gradLength r (variation r w i) x := Real.sqrt_nonneg _
  have he := (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (s := Finset.univ) fun i _ => hf i,
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hf i⟩).trans
      (Finset.sum_le_sum fun i _ => angular_entry r w hg x ha i)
  refine he.trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ T x from Real.sqrt_nonneg _)]

end Curvature.Initial.SelectedLog
