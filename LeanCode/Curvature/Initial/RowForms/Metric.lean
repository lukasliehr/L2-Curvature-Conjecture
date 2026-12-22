import Curvature.Initial.RowForms.Angular
import Curvature.Initial.RowFields.Metric
import Curvature.Initial.TrialCurvature.Frame
import Curvature.Initial.SelectedTheta.Identity

/-!
# Cartesian slots of the extended second form

Convert one slot at a time from the orthonormal metric frame.
The metric is the one fixed in (G1), uniformly over all caps.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowForms
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Sobolev (classicalGradient Gradient axis)
open DiagonalCaps (H1real)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Continuity (frame)
open RowFields (regular axis_le convert_norm)
open TrialCurvature (norm₂_entry norm₃_entry firstSlot firstSlot_eq)
open Incoming.Slots (derivative derivative_apply)
open ForcedStrip.VectorTrace.Elliptic (linear_le)

variable (P : Pair) (w : Sphere)
local notation "ε" => P.ε
local notation "C" => P.C₁
local notation "ν" => P.pair.left.center
local notation "d₀" => P.d
local notation "h₀" => P.caps.scale
local notation "T" => P.G.theta


theorem theta_smooth : ContDiff ℝ ∞ (T w) := SelectedTheta.smooth (regular P) w

theorem linear_axis (x : Ambient) (L : Ambient →L[ℝ] ℝ) {B : ℝ}
    (h : ∀ i, |L (frame (P.G.g x) i)| ≤ B) (j : Fin 3) : |L (axis j)| ≤ 6*B := by
  have hn := (abs_nonneg _).trans (h 0)
  have he : √(∑ i, L (frame (P.G.g x) i)^2) ≤ 3 * B := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine le_trans (b := ∑ _ : Fin 3, B^2) (Finset.sum_le_sum fun i _ =>
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h i) 2)) ?_
    simp
    nlinarith [sq_nonneg B]
  exact (linear_le (P.G.positive x) L _).trans
    ((mul_le_mul he (axis_le P x j) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

theorem theta_entry (x : Ambient) (i j : Fin 3) :
    |entry P w i j x| ≤ 36 * P.G.thetaLength w x := by
  have hh (k : Fin 3) := linear_axis P x (T w x (frame (P.G.g x) k))
    (norm₂_entry (P.G.g x) (fun u v => T w x u v) k) j
  exact (linear_axis P x ((T w x).flip (axis j)) hh i).trans_eq
    (by unfold DiagonalCaps.Geometry.thetaLength; ring)

set_option maxRecDepth 4096 in
theorem theta_derivative (x : Ambient) (i j k : Fin 3) :
    |Chart.formD P.G.metric.dot (T w) x (axis i) (axis j) (axis k)| ≤
      216 * P.G.nablaThetaLength w x := by
  let e := frame (P.G.g x)
  let N := P.G.nablaThetaLength w x
  have hd := (theta_smooth P w).differentiable (by simp) x
  have hh (a b : Fin 3) : |derivative P.G.g (T w) x (e a) (e b) (axis k)| ≤ 6*N := by
    apply linear_axis P x
    intro l
    rw [derivative_apply hd]
    exact norm₃_entry _ _ _ _ _
  have hv (a : Fin 3) : |firstSlot P.G.g (T w) x (axis j) (axis k) (e a)| ≤ 6*(6*N) := by
    rw [firstSlot_eq _ hd,← derivative_apply hd]
    refine linear_axis P x (B := 6*N) ((derivative P.G.g (T w) x (e a)).flip (axis k)) ?_ j
    intro b
    rw [ContinuousLinearMap.flip_apply]
    exact hh a b
  change |Chart.formD (RicciCoordinates.field P.G.g) (T w) x (axis i) (axis j) (axis k)| ≤ _
  rw [← firstSlot_eq _ hd]
  exact (linear_axis P x (B := 6*(6*N)) (firstSlot P.G.g (T w) x (axis j) (axis k)) hv i).trans_eq (by unfold N; ring)

theorem theta_component {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) (i j : Fin 3) :
    eLpNorm (entry P w i j) p volume ≤ ENNReal.ofReal (72 * C * ε) := by
  have hh : eLpNorm (P.G.thetaLength w) p P.G.volumeG ≤ ENNReal.ofReal (C * ε) := by
    rcases hp with rfl|rfl
    · exact le_add_self.trans (le_self_add.trans (P.g3 w))
    exact le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (P.g4 w))))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := P.G.thetaLength w) (c := 36) ?_ p).trans
    ((mul_le_mul_right (convert_norm P hp hh) _).trans_eq ?_)
  · filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ P.G.thetaLength w x from Real.sqrt_nonneg _)]
    exact theta_entry P w x i j
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 36)]
  congr 1
  ring

theorem cov_two (i j k : Fin 3) :
    eLpNorm (fun x => Chart.formD P.G.metric.dot (T w) x (axis i) (axis j) (axis k)) 2 volume ≤
      ENNReal.ofReal (432 * C * ε) := by
  have hh : eLpNorm (P.G.nablaThetaLength w) 2 P.G.volumeG ≤ ENNReal.ofReal (C * ε) :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans (P.g3 w)))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := P.G.nablaThetaLength w) (c := 216) ?_ 2).trans
    ((mul_le_mul_right (convert_norm P (Or.inl rfl) hh) _).trans_eq ?_)
  · filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ P.G.nablaThetaLength w x from Real.sqrt_nonneg _)]
    exact theta_derivative P w x i j k
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 216)]
  congr 1
  ring

end Curvature.Initial.RowForms
