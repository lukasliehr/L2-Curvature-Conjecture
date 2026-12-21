import Curvature.Green.LogLapse.Energy.Algebra
import Curvature.Analysis.ExtendedNorm
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integral bounds for scalar lengths

For `st:global-maximal:lapse-W2`, keep integrability with each integral
bound. Passing from an extended second norm to an ordinary integral
of the square only takes place after proving finiteness.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Green.LogLapse

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b : ℝ} {F G : Y → ℝ}

structure IntegralBound (μ : Measure Y) (F : Y → ℝ) (a : ℝ) : Prop where
  integrable : Integrable F μ
  bound : (∫ x, F x ∂μ) ≤ a

theorem norm_sq_eq (hf : MemLp F 2 μ) :
    eLpNorm F 2 μ ^ 2 = ENNReal.ofReal (∫ x, F x ^ 2 ∂μ) := by
  have he := Sequence.extended_norm_square μ 1 F
  rw [mul_one,eLpNorm_one_eq_lintegral_enorm] at he
  rw [← he,ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (.of_forall fun x => sq_nonneg (F x))]
  simp only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]

theorem norm_le_of_sq (hf : MemLp F 2 μ) (ha : 0 ≤ a)
    (hi : (∫ x, F x ^ 2 ∂μ) ≤ a) : eLpNorm F 2 μ ≤ ENNReal.ofReal (Real.sqrt a) := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [norm_sq_eq hf,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt ha]
  exact ENNReal.ofReal_le_ofReal hi

namespace IntegralBound

theorem add (hF : IntegralBound μ F a) (hG : IntegralBound μ G b) :
    IntegralBound μ (fun x => F x + G x) (a+b) :=
  ⟨hF.integrable.add hG.integrable,(integral_add hF.integrable hG.integrable).trans_le
    (add_le_add hF.bound hG.bound)⟩

theorem scale (hF : IntegralBound μ F a) (hb : 0 ≤ b) :
    IntegralBound μ (fun x => b * F x) (b*a) :=
  ⟨hF.integrable.const_mul _,(integral_const_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hF.bound hb)⟩

theorem const [IsFiniteMeasure μ] (ha : 0 ≤ a) (hμ : μ univ ≤ ENNReal.ofReal b) (hb : 0 ≤ b) :
    IntegralBound μ (fun _ => a) (a*b) := by
  refine ⟨integrable_const _,?_⟩
  rw [integral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hb hμ) ha

theorem square (hF : AEStronglyMeasurable F μ) (ha : 0 ≤ a)
    (hf : eLpNorm F 2 μ ≤ ENNReal.ofReal a) :
    IntegralBound μ (fun x => F x ^ 2) (a^2) := by
  have hm : MemLp F 2 μ := ⟨hF,hf.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm.integrable_sq,(ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ?_⟩
  rw [← norm_sq_eq hm,ENNReal.ofReal_pow ha]
  exact ENNReal.pow_le_pow_left hf

theorem product (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : eLpNorm F 2 μ ≤ ENNReal.ofReal a)
    (hg : eLpNorm G 2 μ ≤ ENNReal.ofReal b) :
    IntegralBound μ (fun x => F x * G x) (a^2 + b^2) := by
  have h₁ : MemLp F 2 μ := ⟨hF,hf.trans_lt ENNReal.ofReal_lt_top⟩
  have h₂ : MemLp G 2 μ := ⟨hG,hg.trans_lt ENNReal.ofReal_lt_top⟩
  have hp := h₁.integrable_mul h₂
  have h := (square hF ha hf).add (square hG hb hg)
  refine ⟨hp,(integral_mono hp h.integrable ?_).trans h.bound⟩
  intro x
  change F x * G x ≤ F x ^ 2 + G x ^ 2
  linarith only [sq_nonneg (F x - G x),sq_nonneg (F x),sq_nonneg (G x)]

end IntegralBound

/-- Uniform second norm bound for each of the two weighted quantities. -/
def energyCost (A C : ℝ) : ℝ :=
  Real.sqrt (72 * (54 * cutoffCost C ^ 2 * C + 113 * A^2))

theorem energyCost_nonneg (A C : ℝ) : 0 ≤ energyCost A C := Real.sqrt_nonneg _

theorem energy_bound [IsFiniteMeasure μ] {A C : ℝ} {Q V D H Z W : Y → ℝ}
    (hC : 0 ≤ C) (hμ : μ univ ≤ ENNReal.ofReal C)
    (hQ : IntegralBound μ (fun x => Q x ^ 2) (A^2))
    (hV : IntegralBound μ (fun x => V x ^ 2) (A^2))
    (hD : IntegralBound μ (fun x => D x ^ 2) (A^2))
    (hH : MemLp H 2 μ) (hZ : MemLp Z 2 μ) (hW : IntegralBound μ W 0)
    (h : ∀ x, H x ^ 2 + Z x ^ 2 ≤ 36 * W x +
      72 * (54 * cutoffCost C ^ 2 + 54 * Q x ^ 2 + 58 * V x ^ 2 + D x ^ 2)) :
    eLpNorm H 2 μ ≤ ENNReal.ofReal (energyCost A C) ∧
    eLpNorm Z 2 μ ≤ ENNReal.ofReal (energyCost A C) := by
  have hc := IntegralBound.const (by positivity : 0 ≤ 54 * cutoffCost C ^ 2) hμ hC
  have he := ((hc.add (hQ.scale (by norm_num : (0:ℝ) ≤ 54))).add
    (hV.scale (by norm_num : (0:ℝ) ≤ 58))).add hD
  have hr := (hW.scale (by norm_num : (0:ℝ) ≤ 36)).add (he.scale (by norm_num : (0:ℝ) ≤ 72))
  have hi := (integral_mono (hH.integrable_sq.add hZ.integrable_sq)
    hr.integrable h).trans hr.bound
  simp only [Pi.add_apply] at hi
  rw [integral_add hH.integrable_sq hZ.integrable_sq] at hi
  refine ⟨norm_le_of_sq hH (by positivity) ?_, norm_le_of_sq hZ (by positivity) ?_⟩
  · linarith only [hi,integral_nonneg (μ := μ) (f := fun x => Z x ^ 2) (fun _ => sq_nonneg _)]
  · linarith only [hi,integral_nonneg (μ := μ) (f := fun x => H x ^ 2) (fun _ => sq_nonneg _)]

end Curvature.Green.LogLapse
