import Curvature.Analysis.CalderonZygmund.CutoffStep.Algebra

/-!
# Multiplication by the unfrozen coefficient

The Frobenius bound on the coefficient error gives an operator
of the same size on each array space, using the same functions
simultaneously for all exponents.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.CutoffStep
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Frozen (Data trace curl Rows)

def variableTrace (b : X → Mat 3 ℝ) (W : X → Hessian) (x : X) := trace (b x) (W x)

theorem trace_continuous : Continuous (Function.uncurry trace) := by
  unfold Function.uncurry trace
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_fst.matrix_elem i j)).mul
    ((EuclideanSpace.proj (𝕜 := ℂ) (i,j)).continuous.comp continuous_snd)

theorem variableTrace_sub (b : X → Mat 3 ℝ) (W V : X → Hessian) :
    variableTrace b (W-V) = variableTrace b W - variableTrace b V :=
  funext fun _ => Frozen.trace_sub _ _ _

theorem variableTrace_meas {b : X → Mat 3 ℝ} (hm : AEStronglyMeasurable b volume)
    {W : X → Hessian} (hw : AEStronglyMeasurable W volume) :
    AEStronglyMeasurable (variableTrace b W) volume :=
  trace_continuous.comp_aestronglyMeasurable₂ hm hw

theorem matrix_ae {b : X → Mat 3 ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hb : eLpNorm b ⊤ volume ≤ ENNReal.ofReal ε) :
    ∀ᵐ x ∂volume, ‖b x‖ ≤ ε := by
  rw [eLpNorm_exponent_top] at hb
  filter_upwards [enorm_ae_le_eLpNormEssSup b volume] with x hx
  rw [← ENNReal.ofReal_le_ofReal_iff hε,ofReal_norm]
  exact hx.trans hb

theorem variableTrace_bound {b : X → Mat 3 ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hm : AEStronglyMeasurable b volume) (hb : eLpNorm b ⊤ volume ≤ ENNReal.ofReal ε)
    (q : ℝ≥0∞) (W : X → Hessian) (hw : MemLp W q volume) :
    MemLp (variableTrace b W) q volume ∧
      eLpNorm (variableTrace b W) q volume ≤ ENNReal.ofReal ε * eLpNorm W q volume := by
  have he : ∀ᵐ x ∂volume, ‖variableTrace b W x‖ ≤ ε * ‖W x‖ := by
    filter_upwards [matrix_ae hε hb] with x hx
    exact (Frozen.trace_bound (b x) (W x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  exact ⟨hw.of_le_mul (variableTrace_meas hm hw.1) he,
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul he q⟩

variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)


include h

theorem inverse_le (p : ℝ) : ENNReal.ofReal lam⁻¹ ≤
    ENNReal.ofReal (Localization.constant p lam Λ) :=
  ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
    (inv_pos.mpr h.positive).le (Localization.one_le_Cp p))

theorem inverse_mul : 1 ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal Λ := by
  rw [← ENNReal.ofReal_mul (inv_pos.mpr h.positive).le,ENNReal.one_le_ofReal]
  exact (inv_mul_cancel₀ h.positive.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left h.order (inv_pos.mpr h.positive).le)

theorem small (p : ℝ) : ENNReal.ofReal (Localization.constant p lam Λ) *
    ENNReal.ofReal (Localization.ε p lam Λ) ≤ 1/2 := by
  have hc := Localization.constant_pos h.positive p Λ
  have he : Localization.constant p lam Λ * Localization.ε p lam Λ = 1/2 := by
    linarith only [Localization.ε_eq h.positive p Λ]
  rw [← ENNReal.ofReal_mul hc.le,he,ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

end Curvature.Elliptic.CZ.CutoffStep
