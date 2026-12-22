import Curvature.Initial.HorizontalGraph.Symbols
import Curvature.Initial.TrialCurvature.Connection

/-!
# Derivative of the Cartesian Christoffel array

For the connection term of (L4), differentiate in the original axes before
taking the Euclidean square sum over all four ordered indices.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LowConnection
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open RicciCoordinates (Γ part)
open Sobolev (axis classicalGradient)
open Local (rotate)
open Continuity (times box Prepared)
open ForcedStrip (Low Phase)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open FirstOrder.Metric (metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}

open TrialCurvature (gamma_algebra inv_derivative first_entry second_entry)

theorem derivative_entry (h : Prepared C ε g k) (x : Ambient) (p l i j : Fin 3) :
    |part p (Γ g l i j) x| ≤ 162 * partialLength g x ^ 2 + 9 * secondPartialLength g x := by
  have hB (a b : Fin 3) : |(g x)⁻¹ a b| ≤ 2 :=
    (ConnectionTrace.matrix_entry _ _ _).trans
      (ConnectionTrace.inv_bound (h.positive _) (fun v => (h.bounds _ v).1))
  rw [(Local.of_radius h.toData).patch.metric₂.Γ_part (mem_univ x),RicciCoordinates.dG]
  refine (abs_add_le ..).trans ((add_le_add
    (gamma_algebra (inv_derivative hB (first_entry g x) p) (first_entry g x) _ _ _)
    (gamma_algebra hB (second_entry g x p) _ _ _)).trans_eq ?_)
  ring

theorem derivative (h : Prepared C ε g k) (x : Ambient) :
    ‖classicalGradient (Low.symbols g) x‖ ≤
      9 * (162 * partialLength g x ^ 2 + 9 * secondPartialLength g x) := by
  have hh (p : Fin 3) (i : Fin 3 × Fin 3 × Fin 3) :
      |classicalGradient (Low.symbols g) x p i| ≤
        162 * partialLength g x ^ 2 + 9 * secondPartialLength g x := by
    let B : Low.Symbols →L[ℝ] ℝ := EuclideanSpace.proj i
    have hb := B.hasFDerivAt.comp x
      ((HorizontalGraph.symbols_smooth h).differentiable (by simp) x).hasFDerivAt
    have he := DFunLike.congr_fun hb.fderiv (axis p)
    exact (congrArg abs he.symm).trans_le (derivative_entry h x p i.1 i.2.1 i.2.2)
  have he : 0 ≤ secondPartialLength g x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine le_trans (b := ∑ _ : Fin 3, ∑ _ : Fin 3 × Fin 3 × Fin 3,
    (162 * partialLength g x ^ 2 + 9 * secondPartialLength g x) ^ 2)
    (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh p i) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end Curvature.Initial.LowConnection
