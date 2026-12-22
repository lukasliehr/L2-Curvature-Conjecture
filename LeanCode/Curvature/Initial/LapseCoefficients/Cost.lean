import Curvature.Initial.IncomingMultipliers.State

/-!
# Compact bounds for the differentiated lapse coefficients

For `st:fd069-2:differentiated`, reuse the compact state space
from the incoming coefficient estimates. The speed is the product
of the lapse and the weight. The inverse metric is independent of
the lapse coordinate.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseCoefficients
open Parabolic.Graph (Field Label Ambient Plane Φ X slope speed)
open Continuity (times box gradLength tangentLength thetaExt)
open SpatialBounds (partialLength vLength DqLength thetaSize)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open IncomingMultipliers (State)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

inductive Coefficient
  | inverse (i j : Fin 2)
  | logDensity
  | drift (i : Fin 2)
  | vertical
  deriving Fintype

namespace Coefficient

def eval : Coefficient → State → ℝ
  | .inverse i j => fun z => (State.gram z)⁻¹ i j
  | .logDensity => fun z => Real.log (√(State.gram z).det)
  | .drift i => fun z => State.lapse z * State.normal z i.castSucc
  | .vertical => fun z => State.lapse z * State.weight z

theorem smooth (e : Coefficient) {z : State} (hz : z ∈ State.K) :
    ContDiffAt ℝ (∞:ℕ∞ω) e.eval z := by
  cases e with
  | inverse i j =>
    exact (RicciCoordinates.coord i j).contDiff.contDiffAt.comp z (State.gram_inverse_smooth hz)
  | logDensity =>
    exact (State.density_smooth hz).log (Real.sqrt_pos.mpr (State.gram_pos hz).det_pos).ne'
  | drift i =>
    exact State.lapse.contDiff.contDiffAt.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff.contDiffAt.comp z (State.normal_smooth hz))
  | vertical => exact State.lapse.contDiff.contDiffAt.mul (State.weight_smooth hz)

theorem bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ e : Coefficient, ∀ z ∈ State.K, ‖fderiv ℝ e.eval z‖ ≤ K := by
  let M := fun z => ∑ e : Coefficient, ‖fderiv ℝ e.eval z‖
  have hc : ContinuousOn M State.K := continuousOn_finsetSum _ fun e _ z hz =>
    (((e.smooth hz).fderiv_right (m := (∞:ℕ∞ω)) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨B,hB⟩ := State.compact.exists_bound_of_continuousOn hc
  refine ⟨max 1 B,le_max_left ..,fun e z hz => ?_⟩
  have hs : ‖fderiv ℝ e.eval z‖ ≤ M z :=
    Finset.single_le_sum (f := fun m : Coefficient => ‖fderiv ℝ m.eval z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ e)
  exact hs.trans ((le_abs_self _).trans ((hB z hz).trans (le_max_right ..)))

def K := bound.choose

theorem one : 1 ≤ K := bound.choose_spec.1

theorem positive : 0 < K := zero_lt_one.trans_le one

theorem apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E → State} {x : E} (e : Coefficient) (hz : DifferentiableAt ℝ z x)
    (hx : z x ∈ State.K) (u : E) :
    |fderiv ℝ (e.eval ∘ z) x u| ≤ K * ‖fderiv ℝ z x u‖ := by
  rw [← Real.norm_eq_abs,fderiv_comp _ ((e.smooth hx).differentiableAt (by simp)) hz,
    ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ e.eval _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (bound.choose_spec.2 e _ hx) (norm_nonneg _))

end Coefficient

def constant : ℝ := Coefficient.K * (Coefficient.K * 1296)

theorem first_le : Coefficient.K * 1296 ≤ constant :=
  le_mul_of_one_le_left (mul_nonneg Coefficient.positive.le (by norm_num)) Coefficient.one

theorem large : 1296 ≤ constant :=
  (le_mul_of_one_le_left (by norm_num) Coefficient.one).trans first_le

theorem constant_one : 1 ≤ constant := (by norm_num : (1:ℝ) ≤ 1296).trans large

end Curvature.Initial.LapseCoefficients
