import Curvature.Initial.Structure.NormalDerivatives.Basic
import Curvature.Initial.Structure.Sources

/-!
# Normal derivative of the acceleration

In Lemma 53.7 (`st:PI-regx:Na-equation`), differentiate the vector
identity v = -aα before estimating. The two qv terms cancel and the
quadratic normal component of the derivative remains.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u
local notation "a" => lapse g u
local notation "v" => dP g u (lapse g u)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

private theorem cancel_q {b r h q x w n : ℝ} (hb : 0 < b) (t : ℝ)
    (he : -q * (-b⁻¹ * x) + -b * r = h + b⁻¹ * q * x + b⁻¹ * w * n) :
    r = -b⁻¹ * (h + t - t) - (b⁻¹ ^ 2 * w) * n := by
  calc
    r = -b⁻¹ * (-b * r) := by
      rw [← mul_assoc,neg_mul_neg,inv_mul_cancel₀ hb.ne',one_mul]
    _ = _ := by linear_combination (-b⁻¹) * he

/-- Full ambient normal derivative, including its normal component. -/
theorem normal_alpha (hp : p ∈ U) :
    D.metric.vectorDerivative D.alpha p (N p) =
      -(a p)⁻¹ • (dP g u (q g u) p - D.shape p (v p)) -
        ((a p)⁻¹ ^ 2 * g p (v p) (v p)) • N p := by
  apply D.metric.nondegenerate p
  ext Y
  have ht : D.theta p (v p) (proj g u p Y) = D.theta p (v p) Y := by
    rw [proj_apply,map_sub,map_smul,D.theta_normal_right hp,smul_zero,sub_zero]
  have hv := D.covV_normal hp Y
  rw [covV,D.lapse_gradient_derivative hp,D.alpha_eq hp,map_add,add_apply,
    map_smul,map_smul,map_smul,smul_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at hv
  rw [map_sub,sub_apply,map_smul,map_smul,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,map_sub,sub_apply,D.shape_lower,
    D.dP_pair hp,D.d_q hp,ht]
  exact cancel_q (D.lapse_pos hp) _ hv

theorem inv_le_two_of_half_le {b : ℝ} (ha : 1 / 2 ≤ b) : b⁻¹ ≤ 2 := by
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) ha).trans_eq (by norm_num)

theorem alpha_length_le (hp : p ∈ U) (ha : 1 / 2 ≤ a p) :
    √(g p (D.alpha p) (D.alpha p)) ≤ 2 * √(g p (v p) (v p)) := by
  rw [D.alpha_eq hp,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,neg_mul_neg,← sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr (D.lapse_pos hp).le)]
  exact mul_le_mul_of_nonneg_right (inv_le_two_of_half_le ha) (Real.sqrt_nonneg _)

/-- Differentiate the bilinear field and each of its two arguments. -/
theorem normal_k_alpha_N (k : BilinearField I M)
    (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U) (hp : p ∈ U) :
    normalAction g u (fun r => k r (D.alpha r) (N r)) p =
      Tensor.evaluate Fin.elim0 ![N p,D.alpha p,N p]
        (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
          (Tensor.ofFormField k) p) +
      k p (D.metric.vectorDerivative D.alpha p (N p)) (N p) +
      k p (D.alpha p) (D.alpha p) := by
  letI := tangent_finite I p
  have he := D.normalK_action k hk D.open_set (Subset.refl U) hp D.smooth_alpha D.smooth_normal
  rw [normalK,normalKTensor,Optical.bilinear_apply,Tensor.covAlong,
    ← Tensor.covariantDerivative_insert,Optical.value_insert] at he
  exact (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp he.symm)).trans (add_right_comm _ _ _)

end Curvature.Initial.LocalLevels.Data
