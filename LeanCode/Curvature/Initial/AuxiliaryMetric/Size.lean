import Curvature.Initial.AuxiliaryMetric.Connection

/-!
# A single bound for the Cartesian coefficients

Use the H¹ identity in the exact graph convention and the
quadratic derivative estimate with only the upper bound one on
the data size. The constant precedes the choice of input.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AuxiliaryMetric
open Annulus (CutoffInput Parameters)
open Annulus.Defects (Conclusion comparison)
open Extension.Classical (Choices Setup MatArray Matrix3 entries)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form)
open Sobolev (classicalGradient)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open FirstOrder.Metric (G metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open LowConnection (derivativeCost globalCost)

def size (g : Field) :=
  H2real (metricError g) + Bounds.sup (metricError g) +
    H1real (Low.symbols g) + eLpNorm (Low.symbols g) 4 volume

def constant (C : ℝ) := max 1 (5 * C + globalCost C)

theorem constant_one (C : ℝ) : 1 ≤ constant C := le_max_left ..

variable {c : Choices} {S : Setup c} {p : Parameters S} {C : ℝ} {T : ℕ → ℝ}
    {D : CutoffInput p}
local notation "ε" => D.d.η.toReal

theorem symbols_lp {q : ℝ≥0∞} {A : ℝ}
    (hp : eLpNorm (partialLength D.g) q volume ≤ ENNReal.ofReal A) :
    eLpNorm (Low.symbols D.g) q volume ≤ ENNReal.ofReal (54 * A) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 54)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := partialLength D.g) ?_ q).trans
    (mul_le_mul_right hp _)
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ partialLength D.g x from Real.sqrt_nonneg _)]
  exact symbol_bound D x

theorem symbols_four (h : Conclusion D C T) (hc : 1 ≤ C) :
    eLpNorm (Low.symbols D.g) 4 volume ≤ ENNReal.ofReal (54 * (metricCost C * ε)) :=
  symbols_lp (first_four h hc)

theorem derivative_two (h : Conclusion D C T) (hc : 1 ≤ C) (he : ε ≤ 1) :
    eLpNorm (classicalGradient (Low.symbols D.g)) 2 volume ≤
      ENNReal.ofReal (derivativeCost C * ε) := by
  have hp : 0 ≤ ε := ENNReal.toReal_nonneg
  have hu := ((PrefixTilt.partial_continuous D.smooth_metric).pow 2).aestronglyMeasurable
    (μ := volume)
  have hv := (TrialCurvature.second_continuous D.smooth_metric).aestronglyMeasurable
    (μ := volume)
  have hh := eLpNorm_add_le (hu.const_smul (1458:ℝ)) (hv.const_smul (81:ℝ))
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 1458),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 81)] at hh
  refine le_trans (eLpNorm_mono_real (fun x => symbol_gradient D x))
    (hh.trans ((add_le_add (mul_le_mul_right (squared h hc he) _)
      (mul_le_mul_right (second_two h) _)).trans_eq ?_))
  have hl := zero_le_one.trans hc
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1458),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 81),
    ← ENNReal.ofReal_add (by positivity) (by positivity),derivativeCost]
  congr 1
  ring

theorem symbols_h1 (h : Conclusion D C T) (hc : 1 ≤ C) (he : ε ≤ 1) :
    H1real (Low.symbols D.g) ≤ ENNReal.ofReal
      (54 * (√2 * C * ε) + derivativeCost C * ε) := by
  have hp : 0 ≤ ε := ENNReal.toReal_nonneg
  have hl := zero_le_one.trans hc
  have hd : 0 ≤ derivativeCost C := by unfold derivativeCost; positivity
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have hs := symbols_lp (first_two h)
  have ht := derivative_two h hc he
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [Bounds.VerticalTrace.real_energy ((symbols_smooth D).of_le (by simp)) (symbols_compact D),
    add_sq]
  exact add_le_add ((ENNReal.pow_le_pow_left hs).trans le_self_add) (ENNReal.pow_le_pow_left ht)

theorem bound (h : Conclusion D C T) (hc : 1 ≤ C) (he : ε ≤ 1) :
    size D.g ≤ ENNReal.ofReal (constant C * ε) := by
  have hp : 0 ≤ ε := ENNReal.toReal_nonneg
  have hl := zero_le_one.trans hc
  have hm := metricCost_nonneg C
  have hd : 0 ≤ derivativeCost C := by unfold derivativeCost; positivity
  refine (add_le_add (add_le_add (add_le_add (metric_h2 h) (metric_sup h))
    (symbols_h1 h hc he)) (symbols_four h hc)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_
    (mul_le_mul_of_nonneg_right (show 5 * C + globalCost C ≤ constant C from le_max_right ..) hp))
  exact le_of_eq (by unfold globalCost; ring)

end Curvature.Initial.AuxiliaryMetric
