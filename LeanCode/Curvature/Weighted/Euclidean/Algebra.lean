import Curvature.Weighted.Euclidean.Multiplier

/-!
# Pointwise expansion of the differentiated tests

The trace of the full Hessian equals the source. Keep all nine
ordered entries in a single Hilbert sum for the cross term involving
the derivative of the multiplier.

See `sc:weighted-elliptic:euclidean`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Euclidean

open Sobolev Sobolev.Homogeneous Elliptic.QuotientEnergy


private def product (a b : X) : Hess := WithLp.toLp 2 fun i => a i • b

private theorem product_norm (a b : X) : ‖product a b‖ = ‖a‖ * ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [gradient_norm_sq, mul_pow,gradient_norm_sq a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    change ‖a i • b‖ ^ 2 = _
    rw [norm_smul,mul_pow]

def residual (m : ℝ) (d G : X) (H : Hess) (f : ℝ) (i : Fin 3) : ℝ :=
  ⟪H i,testRow m d G H i⟫ - f * (testRow m d G H i) i

private theorem expansion (m : ℝ) (d G : X) (H : Hess) (f : ℝ) :
    (∑ i, residual m d G H f i) =
      ‖m • H‖ ^ 2 - (m * f) * (m * ∑ i, H i i) +
        2 * ⟪m • H,product G d⟫ - 2 * ⟪(m * f) • d,G⟫ := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,gradient_norm_sq,
    PiLp.inner_apply,PiLp.inner_apply]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪H i,m ^ 2 • H i + (2 * m * G i) • d⟫ -
      f * (m ^ 2 * H i i + 2 * m * G i * d i) =
    m ^ 2 * ‖H i‖ ^ 2 - m * f * (m * H i i) +
      2 * ⟪m • H i,G i • d⟫ - 2 * ⟪m * f * d i,G i⟫
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,Real.inner_apply]
  ring

theorem pointwise_estimate {m : ℝ} {d : X} (hd : ‖d‖ ≤ 1) (G : X) {H : Hess} {f : ℝ}
    (ht : ∑ i, H i i = f) :
    ‖m • H‖ ^ 2 ≤ ‖m • f‖ ^ 2 + 2 * (‖G‖ * ‖m • f‖ + ‖G‖ * ‖m • H‖) +
      ∑ i, residual m d G H f i := by
  have hh : -⟪m • H,product G d⟫ ≤ ‖G‖ * ‖m • H‖ := by
    apply (neg_le_abs _).trans
    rw [mul_comm ‖G‖]
    apply (abs_real_inner_le_norm _ _).trans
    rw [product_norm]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hd) (norm_nonneg _)
  have hf : ⟪(m * f) • d,G⟫ ≤ ‖G‖ * ‖m • f‖ := by
    apply (real_inner_le_norm _ _).trans
    rw [norm_smul,mul_comm ‖G‖]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hd) (norm_nonneg _)
  have hs : ‖m • f‖ ^ 2 = m * f * (m * f) := by
    rw [smul_eq_mul,Real.norm_eq_abs,sq_abs,sq]
  rw [expansion,ht]
  linarith

end Curvature.Weighted.Euclidean
