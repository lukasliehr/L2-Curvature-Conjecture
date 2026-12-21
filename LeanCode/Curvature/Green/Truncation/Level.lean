import Curvature.Green.Truncation.Cap
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# The level-set bound for a unit source

The level estimate for an energy element only needs an almost-everywhere
lower bound on a set. Use it both on truncated inverse values and on
the differences of positive parts of squared section lengths.

See `st:green:truncation-bounds`.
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

variable {h : SobolevBound hg S} {f : Source hg} {a : ℝ} {D : Set M}

theorem energy_level (u : Space h) (ha : 0 < a)
    (hu : ∀ᵐ x ∂volumeMeasure hg, x ∈ D → a ≤ u.value x) :
    volumeMeasure hg D < ⊤ ∧
      a ^ 6 * (volumeMeasure hg).real D ≤ (S * ‖u‖) ^ 6 := by
  let μ := volumeMeasure hg
  let L := {x | ENNReal.ofReal a ≤ ‖u.value x‖ₑ}
  have hm : μ D ≤ μ L := by
    apply measure_mono_ae
    filter_upwards [hu] with x hx hD
    change ENNReal.ofReal a ≤ ‖u.value x‖ₑ
    rw [← ofReal_norm,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((hx hD).trans (le_abs_self _))
  have hi := Lp.memLp u.value
  have hf : μ L < ⊤ := hi.meas_ge_lt_top'_enorm (by norm_num) (by simp)
    (ENNReal.ofReal_pos.mpr ha).ne' (by simp)
  have he := mul_meas_ge_le_pow_eLpNorm' μ (p := 6) (by norm_num) (by simp)
    hi.aestronglyMeasurable (ENNReal.ofReal a)
  have hb := (mul_le_mul_right hm _).trans he
  have ht := ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg
    ENNReal.toReal_nonneg hi.eLpNorm_ne_top).ne hb
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal ha.le,← Lp.norm_def] at ht
  norm_num at ht
  exact ⟨hm.trans_lt hf,ht.trans (pow_le_pow_left₀ (norm_nonneg _) u.sobolev _)⟩

theorem cube_root_cube {m : ℝ} (hm : 0 ≤ m) : (m ^ (1 / 3 : ℝ)) ^ 3 = m := by
  simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hm (show (3:ℕ) ≠ 0 by decide)

theorem energy_level_sq (u : Space h) (ha : 0 < a)
    (hu : ∀ᵐ x ∂volumeMeasure hg, x ∈ D → a ≤ u.value x) :
    volumeMeasure hg D < ⊤ ∧
      a ^ 2 * ((volumeMeasure hg).real D) ^ (1 / 3 : ℝ) ≤ S ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨hi,hb⟩ := energy_level u ha hu
  refine ⟨hi,(pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow,cube_root_cube measureReal_nonneg,← mul_pow,← pow_mul,← pow_mul]
  exact hb

theorem inverse_level (h : SobolevBound hg S) (hf : UnitSource f)
    {U : M → ℝ} (hu : ⇑(inverse h f).value =ᵐ[volumeMeasure hg] U) (ha : 0 < a) :
    volumeMeasure hg {x | a < U x} ≤ ENNReal.ofReal (S ^ 6 / a ^ 3) := by
  obtain ⟨v,hv,_,hb⟩ := inverse_truncation h hf hu ha.le
  obtain ⟨hi,hl⟩ := energy_level (D := {x | a < U x}) v ha (by
    filter_upwards [hv] with x hx ha'
    exact (le_min (le_of_lt ha') le_rfl).trans_eq hx.symm)
  rw [v.norm_differential] at hb
  rw [ENNReal.le_ofReal_iff_toReal_le hi.ne (by positivity),le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (sq_nonneg ‖v‖) hb 3
  apply le_of_mul_le_mul_left _ (pow_pos ha 3)
  calc
    _ = a ^ 6 * (volumeMeasure hg).real {x | a < U x} := by unfold Measure.real; ring
    _ ≤ (S * ‖v‖) ^ 6 := hl
    _ = S ^ 6 * (‖v‖ ^ 2) ^ 3 := by ring
    _ ≤ S ^ 6 * a ^ 3 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := mul_comm _ _

end Curvature.Green
