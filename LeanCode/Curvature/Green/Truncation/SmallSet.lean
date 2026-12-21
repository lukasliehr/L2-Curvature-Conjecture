import Curvature.Green.Truncation.Moments

/-!
# Small-set bounds for the energy inverse

For `st:green:truncation-bounds`, work with any representative of
the source solution. The constants hold for every restriction of
finite volume, including sets of zero measure.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ}

variable (h : SobolevBound hg S) {f : Source hg} (hf : UnitSource f)
    {U : M → ℝ} (hu : ⇑(inverse h f).value =ᵐ[volumeMeasure hg] U)
    {D : Set M} (hD : volumeMeasure hg D < ⊤)
include hf hu hD

theorem inverse_moments :
    let μ := volumeMeasure hg
    (∫⁻ x in D, ‖U x‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (3 * S ^ 4 * (μ.real D) ^ (1 / 3 : ℝ)) ∧
    (∫⁻ x in D, ‖U x‖ₑ ∂μ) ≤ ENNReal.ofReal (3 / 2 * S ^ 2 * (μ.real D) ^ (2 / 3 : ℝ)) := by
  by_cases hm : volumeMeasure hg D = 0
  · simp [Measure.restrict_eq_zero.mpr hm]
  rcases h.1.eq_or_lt with he|hs
  · have hh : (inverse h f).value = 0 :=
      norm_le_zero_iff.mp ((inverse h f).sobolev.trans (mul_nonpos_of_nonpos_of_nonneg he.ge (norm_nonneg _)))
    rw [hh] at hu
    have hz := ae_restrict_of_ae (s := D) (hu.symm.trans (Lp.coeFn_zero _ _ _))
    have hz₁ : ∫⁻ x in D, ‖U x‖ₑ ∂volumeMeasure hg = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      filter_upwards [hz] with x hx using by simp [hx]
    have hz₂ : ∫⁻ x in D, ‖U x‖ₑ ^ 2 ∂volumeMeasure hg = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      filter_upwards [hz] with x hx using by simp [hx]
    simp [hz₁,hz₂]
  refine moments_pos (((Lp.memLp _).ae_eq hu).1.aemeasurable) ?_ hD
    (ENNReal.toReal_pos hm hD.ne) hs
  intro t ht
  refine (measure_mono_ae ?_).trans (inverse_level h hf hu ht)
  filter_upwards [hu,inverse_nonneg h hf.nonnegative] with x hx h₀
  change t < ‖U x‖ → t < U x
  rw [Real.norm_of_nonneg (h₀.trans_eq hx)]
  exact id

theorem inverse_square :
    (∫ x in D, U x ^ 2 ∂volumeMeasure hg) ≤
      3 * S ^ 4 * (volumeMeasure hg).real D ^ (1 / 3 : ℝ) := by
  have hm : AEStronglyMeasurable U (volumeMeasure hg) := ((Lp.memLp _).ae_eq hu).1
  have he : ∫ x in D, U x ^ 2 ∂volumeMeasure hg =
      (∫⁻ x in D, ‖U x‖ₑ ^ 2 ∂volumeMeasure hg).toReal := by
    have hi := integral_norm_eq_lintegral_enorm (μ := (volumeMeasure hg).restrict D)
      (f := fun x => U x ^ 2) ((hm.pow 2).restrict)
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),enorm_pow] at hi
    exact hi
  rw [he]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (inverse_moments h hf hu hD).1

theorem inverse_small_set :
    eLpNorm U 2 ((volumeMeasure hg).restrict D) ≤
      ENNReal.ofReal (Real.sqrt 3 * S ^ 2 * (volumeMeasure hg).real D ^ (1 / 6 : ℝ)) ∧
    eLpNorm U 1 ((volumeMeasure hg).restrict D) ≤
      ENNReal.ofReal (3 / 2 * S ^ 2 * (volumeMeasure hg).real D ^ (2 / 3 : ℝ)) := by
  obtain ⟨hl,hr⟩ := inverse_moments h hf hu hD
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)]
  refine ⟨?_,hr⟩
  norm_num only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  refine (ENNReal.rpow_le_rpow hl (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),show S^4 = (S^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _),Real.sqrt_eq_rpow ((volumeMeasure hg).real D ^ (1 / 3 : ℝ)),
    ← Real.rpow_mul measureReal_nonneg]
  norm_num

end Curvature.Green
