import Curvature.Atoms.WeightedDilation
import Curvature.Extension.Classical.Final.Dyadic.Scaling

/-!
# Comparing individual normalized derivative terms

Lemma 36.24 (`st:fd039-1:normalized-weights`). The zero order
metric term loses one factor of four because its weight decreases.
All remaining terms have nonnegative exponent.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

noncomputable section

namespace Curvature.Atoms.NormalizedWeights

open Weighted (X JetIndex degree)
open Extension.Classical (classicalPartial)
open Extension.Classical.Final (partial_rescale partial_rescale_smul)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cost (w : ℕ) := ENNReal.ofReal ((4:ℝ) ^ ((w:ℝ) - 3/2))

theorem cost_finite (w : ℕ) : cost w < ⊤ := ENNReal.ofReal_lt_top

theorem cost_two : cost 2 = 2 := by
  rw [cost,show ((2:ℕ):ℝ) - 3/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  norm_num
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

def weight (p : ℝ) (x : X) := (1 + ‖x‖)^p

private theorem scale_term {p a : ℝ} {w : ℕ} (f : X → E)
    (hb : ∀ x : X, |a| * weight p ((4:ℝ)⁻¹ • x) ≤ 4^w * weight p x) :
    eLpNorm (fun x => weight p x • a • f ((4:ℝ) • x)) 2 volume ≤
      cost w * eLpNorm (fun x => weight p x • f x) 2 volume := by
  rw [weighted_dilation (by norm_num : (0:ℝ) < 4) (weight p) (fun x => a • f x)]
  have he : ENNReal.ofReal ((4:ℝ) ^ (-3/2:ℝ)) * ENNReal.ofReal ((4:ℝ)^w) = cost w := by
    rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 4),cost,show -3/2 + (w:ℝ) = (w:ℝ)-3/2 by ring]
  rw [← he,mul_assoc]
  refine mul_le_mul_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _) _
  filter_upwards with x
  have hw (y : X) : 0 ≤ weight p y := by unfold weight; positivity
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (hw _),
    Real.norm_of_nonneg (hw x),Real.norm_eq_abs,← mul_assoc,← mul_assoc,mul_comm _ |a|]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private theorem increasing {p : ℝ} (hp : 0 ≤ p) {q w : ℕ} (hq : q ≤ w) (x : X) :
    (4:ℝ)^q * weight p ((4:ℝ)⁻¹ • x) ≤ 4^w * weight p x := by
  have hx : 1 + ‖(4:ℝ)⁻¹ • x‖ ≤ 1 + ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (4:ℝ)⁻¹)]
    linarith [norm_nonneg x]
  unfold weight
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) hq)
    (Real.rpow_le_rpow (by positivity) hx hp) (by positivity) (by positivity)

private theorem decreasing {w : ℕ} (hw : 1 ≤ w) (x : X) :
    (4:ℝ)^0 * weight (-1) ((4:ℝ)⁻¹ • x) ≤ 4^w * weight (-1) x := by
  rw [weight,weight,Real.rpow_neg_one,Real.rpow_neg_one,pow_zero,one_mul,
    norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (4:ℝ)⁻¹)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) hw) (by positivity))
  rw [pow_one,← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith

theorem metric {w : ℕ} (hw : 1 ≤ w) {f : X → E} (hf : ContDiff ℝ ∞ f) :
    weightedSum w (-1/2) (fun x => f ((4:ℝ) • x)) ≤ cost w * weightedSum w (-1/2) f := by
  rw [weightedSum,weightedSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hq : degree α.val ≤ w := Weighted.mem_indices.mp α.property
  simp only [partial_rescale hf (by norm_num : (0:ℝ) < 4)]
  apply scale_term
  intro x
  rw [abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^degree α.val)]
  by_cases hz : degree α.val = 0
  · rw [hz,show -(-1/2 : ℝ)-3/2+((0:ℕ):ℝ) = -1 by norm_num]
    exact decreasing hw x
  · have : 1 ≤ (degree α.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    exact increasing (by linarith) hq x

private theorem constant (c : ℝ) (f : X → E) (α : Weighted.Index) :
    classicalPartial α (fun x => c • f x) = fun x => c • classicalPartial α f x := by
  unfold classicalPartial
  generalize Sobolev.coordinateDirections α = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Sobolev.directional,Sobolev.directional,ih]
    funext x
    change fderiv ℝ (c • Sobolev.directional l f) x i = _
    rw [fderiv_const_smul_field]
    rfl

theorem second (w : ℕ) {σ : ℝ} (hs : |σ| = 1) {f : X → E} (hf : ContDiff ℝ ∞ f) :
    weightedSum w (-3/2) (fun x => σ • (4:ℝ) • f ((4:ℝ) • x)) ≤
      cost (w+1) * weightedSum w (-3/2) f := by
  rw [weightedSum,weightedSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hq : degree α.val ≤ w := Weighted.mem_indices.mp α.property
  have he (x : X) : classicalPartial α.val (fun y => σ • (4:ℝ) • f ((4:ℝ) • y)) x =
      (σ * 4^(degree α.val+1)) • classicalPartial α.val f ((4:ℝ) • x) := by
    rw [constant σ (fun y => (4:ℝ) • f ((4:ℝ) • y))]
    dsimp only
    rw [partial_rescale_smul hf (by norm_num : (0:ℝ) < 4),smul_smul]
  simp only [he]
  apply scale_term
  intro x
  rw [abs_mul,hs,one_mul,abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)^(degree α.val+1))]
  exact increasing (by linarith [Nat.cast_nonneg (α := ℝ) (degree α.val)]) (Nat.succ_le_succ hq) x

end Curvature.Atoms.NormalizedWeights
