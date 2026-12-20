import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Finiteness in the classical Sobolev estimate

Lemma 4.4 (`st:xb-004:sobolev-norms`) and item (4) of Remark 4.3.
The constant is fixed by the measure, the source and the exponent, before
the inner product target and function are chosen.
-/

open MeasureTheory Module
open scoped ENNReal NNReal

namespace Curvature.Fourier

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Extended version with the reciprocal relation in the real numbers. -/
theorem sobolev_extended {p q : ℝ≥0} (hp : 1 ≤ p) (hd : 0 < finrank ℝ W)
    (hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ W : ℝ)⁻¹)
    {u : W → F} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    eLpNorm u q μ ≤ eLpNormLESNormFDerivOfEqInnerConst μ p * eLpNorm (fderiv ℝ u) p μ :=
  eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hu hs hp hd (by rwa [NNReal.coe_inv])

/-- Both norms are finite. The same constant works independently of the target. -/
theorem sobolev_norms {p : ℝ≥0} (hp : 1 ≤ p) (hpd : p < finrank ℝ W)
    {u : W → F} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    let q : ℝ≥0 := (finrank ℝ W : ℝ≥0) * p / (finrank ℝ W - p)
    MemLp u q μ ∧ MemLp (fderiv ℝ u) p μ ∧
      lpNorm u q μ ≤ (eLpNormLESNormFDerivOfEqInnerConst μ p : ℝ) * lpNorm (fderiv ℝ u) p μ := by
  let q : ℝ≥0 := (finrank ℝ W : ℝ≥0) * p / (finrank ℝ W - p)
  have hpos : (0 : ℝ) < p := NNReal.coe_pos.mpr (zero_lt_one.trans_le hp)
  have hlt : (p : ℝ) < finrank ℝ W := by exact_mod_cast hpd
  have hd : (0 : ℝ) < finrank ℝ W := hpos.trans hlt
  have hq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (finrank ℝ W : ℝ)⁻¹ := by
    rw [show q = _ from rfl, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpd.le,
      NNReal.coe_natCast, inv_div]
    field_simp
  have hf : MemLp u q μ := hu.continuous.memLp_of_hasCompactSupport hs
  have hg : MemLp (fderiv ℝ u) p μ :=
    (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hs.fderiv ℝ)
  have h := sobolev_extended μ hp (by exact_mod_cast hd) hq hu hs
  refine ⟨hf, hg, ?_⟩
  have hfin := ENNReal.mul_ne_top (ENNReal.coe_ne_top
    (r := eLpNormLESNormFDerivOfEqInnerConst μ p)) hg.eLpNorm_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm hf.1, toReal_eLpNorm hg.1]
    using ENNReal.toReal_mono hfin h

end Curvature.Fourier
