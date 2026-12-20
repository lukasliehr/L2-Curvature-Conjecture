import Curvature.Extension.Classical.Final.Dyadic.Scaling
import Curvature.Sobolev.Threshold

/-!
# Exterior derivatives at the scale 1 + |x|

For each evaluation point we choose the scale once and differentiate
in the rescaled variable. One square-integrable majorant controls all
orders after multiplication by their Cartesian weights.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology Real

namespace Curvature.Extension.Classical.Final

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : X → E} {k : X → F} {m : ℕ} {R α C δ : ℝ}

theorem AnnulusBound.derivatives (h : AnnulusBound u k m α C δ) (hu : ContDiff ℝ ∞ u)
    (hk : ContDiff ℝ ∞ k) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (β : Weighted.JetIndex m) (hR : 4 ≤ R) {y : X} (hy : y ∈ shellA) :
    R ^ Weighted.degree β.val * ‖classicalPartial β.val u (R • y)‖ +
      R ^ (Weighted.degree β.val + 1) * ‖classicalPartial β.val k (R • y)‖ ≤ C * δ / R := by
  have hr : 0 < R := by linarith
  have hi := (add_le_add
    (partial_le_holderNorm (fun z ↦ u (R • z)) hy m α β)
    (partial_le_holderNorm (fun z ↦ R • k (R • z)) hy m α β)).trans (h R hR)
  rw [partial_rescale hu hr, partial_rescale_smul hk hr,
    ← ofReal_norm, ← ofReal_norm, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ R ^ Weighted.degree β.val),
    Real.norm_of_nonneg (by positivity : 0 ≤ R ^ (Weighted.degree β.val+1)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hi
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hi

theorem exterior_shell {x : X} (hx : 3 ≤ ‖x‖) : (p x)⁻¹ • x ∈ shellA := by
  have hp := p_pos x
  rw [shellA, mem_setOf, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hp,
    inv_mul_le_iff₀ hp]
  unfold p
  constructor <;> linarith

theorem AnnulusBound.exterior (h : AnnulusBound u k m α C δ) (hu : ContDiff ℝ ∞ u)
    (hk : ContDiff ℝ ∞ k) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (β : Weighted.JetIndex m) (x : X) (hx : 3 ≤ ‖x‖) :
    ‖multiplier (-1/2) β.val x • classicalPartial β.val u x‖ +
      ‖multiplier (-3/2) β.val x • classicalPartial β.val k x‖ ≤ C * δ * (p x ^ (2:ℕ))⁻¹ := by
  have hp := p_pos x
  have hR : 4 ≤ p x := by unfold p; linarith
  have hi := h.derivatives hu hk hC hδ β hR (exterior_shell hx)
  rw [smul_inv_smul₀ hp.ne'] at hi
  have h₁ : Weighted.exponent (-1/2) β.val = (Weighted.degree β.val : ℝ) - 1 := by
    unfold Weighted.exponent
    ring
  have h₂ : Weighted.exponent (-3/2) β.val = (Weighted.degree β.val : ℝ) := by
    unfold Weighted.exponent
    ring
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (multiplier_pos _ _ _).le,
    Real.norm_of_nonneg (multiplier_pos _ _ _).le, multiplier, multiplier, h₁, h₂,
    Real.rpow_sub hp, Real.rpow_natCast, Real.rpow_one]
  refine le_trans (b := (p x ^ Weighted.degree β.val * ‖classicalPartial β.val u x‖ +
      p x ^ (Weighted.degree β.val+1) * ‖classicalPartial β.val k x‖) / p x) ?_ ?_
  · rw [pow_succ]
    exact le_of_eq (by field_simp)
  · apply (div_le_div_of_nonneg_right hi hp.le).trans_eq
    field_simp

theorem inverse_weight_pointwise (x : X) :
    ‖(p x ^ (2:ℕ))⁻¹‖ ≤ (1 + 4 * π ^ 2) * ‖Sobolev.weight x ^ (-(2:ℝ))‖ := by
  have hp := p_pos x
  have hw := Sobolev.weight_pos x
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_neg hw.le, Real.rpow_two, Sobolev.weight_sq, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_add, mul_one]
  have h₁ : 1 ≤ p x ^ 2 := one_le_pow₀ (by simp [p])
  have h₂ : ‖x‖ ^ 2 ≤ p x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simp [p]) _
  rw [mul_comm (p x ^ 2)]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem inverse_weight_bound :
    eLpNorm (fun x : X ↦ (p x ^ (2:ℕ))⁻¹) 2 volume ≤
      ENNReal.ofReal (1 + 4 * π ^ 2) * Sobolev.embeddingConstant 3 2 :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall inverse_weight_pointwise) 2

theorem inverse_weight_mem : MemLp (fun x : X ↦ (p x ^ (2:ℕ))⁻¹) 2 :=
  ⟨((p_continuous.pow 2).inv₀ (fun x ↦ pow_ne_zero _ (p_pos x).ne')).aestronglyMeasurable,
    inverse_weight_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Sobolev.embeddingConstant_lt_top_iff 3 2).mpr (by norm_num)))⟩

end Curvature.Extension.Classical.Final
