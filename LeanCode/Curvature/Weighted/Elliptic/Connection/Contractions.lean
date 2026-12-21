import Curvature.Weighted.Elliptic.Operator.Basic
import Curvature.Harmonic.Buffered.Contractions

/-!
# Christoffel contractions of weak scalar derivatives

The drift vector contracts the first two matrix slots of the complete
ordered Christoffel array. These bounds for `st:fe016-1:connection`
and `st:weighted-elliptic-b:filled-inverse` do not require any choice
of representative for the weak jets.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic.Buffered (symbols array_sq)
open RicciCoordinates (Γ Mat)

def drift (G : X → Mat 3) (x : X) : X :=
  WithLp.toLp 2 fun k => ∑ i, ∑ j, (G x)⁻¹ i j * Γ G k i j x

theorem scalar_contraction (B : Mat 3) (H : Sobolev.Gradient 3 X) :
    |∑ i, ∑ j, B i j * H i j| ≤ ‖B‖ * ‖H‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,frobenius_norm_sq,Sobolev.gradient_norm_sq]
  simpa only [Fintype.sum_prod_type,EuclideanSpace.real_norm_sq_eq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 3 × Fin 3 => B i.1 i.2)
      (fun i => H i.1 i.2)

theorem drift_bound (G : X → Mat 3) (x : X) : ‖drift G x‖ ≤ ‖(G x)⁻¹‖ * ‖symbols G x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,frobenius_norm_sq,array_sq]
  conv_rhs =>
    rhs
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i k => ∑ j, symbols G x i j k ^ 2),Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [Fintype.sum_prod_type] using!
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 3 × Fin 3 => (G x)⁻¹ i.1 i.2)
      (fun i => Γ G k i.1 i.2 x)

theorem drift_gradient (G : X → Mat 3) (x a : X) :
    |∑ k, drift G x k * a k| ≤ ‖drift G x‖ * ‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq ..

theorem laplace_drift (Ω : Region) (G : X → Mat 3) (z : X → ℝ) (x : X) :
    Geometric.laplace Ω G z x = (∑ i, ∑ j, (G x)⁻¹ i j * hessian Ω z x i j) -
      ∑ k, drift G x k * gradient Ω z x k := by
  simp only [Geometric.laplace,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  refine congrArg (_ - ·) ?_
  trans ∑ i, ∑ k, ∑ j, (G x)⁻¹ i j * (Γ G k i j x * gradient Ω z x k)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  simp only [drift,WithLp.ofLp_toLp,Finset.sum_mul,mul_assoc]

theorem laplace_bound (Ω : Region) (G : X → Mat 3) (z : X → ℝ) (x : X) {Λ : ℝ}
    (hi : ‖(G x)⁻¹‖ ≤ √3 * Λ) :
    |Geometric.laplace Ω G z x| ≤
      √3 * Λ * (‖hessian Ω z x‖ + ‖symbols G x‖ * ‖gradient Ω z x‖) := by
  rw [laplace_drift]
  refine (abs_sub _ _).trans ((add_le_add (scalar_contraction _ _) (drift_gradient ..)).trans ?_)
  rw [mul_add,← mul_assoc (√3 * Λ)]
  exact add_le_add (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((drift_bound G x).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _))

end Curvature.Weighted.Elliptic
