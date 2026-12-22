import Curvature.Initial.AuxiliaryMetric.Size
import Curvature.Initial.MetricCoefficients.Basic
import Curvature.Analysis.PositiveMatrix

/-!
# Ellipticity, square-root density and the volume comparison

Both normalized metrics admit the same exact density bounds. A
change of volume in either direction costs at most 2^(3/(2p))
in the p-th norm.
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

open MetricCoefficients (J)

variable {c : Choices} {S : Setup c} {p : Parameters S} {C : ℝ} {T : ℕ → ℝ}
    {D : CutoffInput p}
local notation "ε" => D.d.η.toReal

theorem physical_positive (D : CutoffInput p) (x : Ambient) : (D.h x).PosDef := by
  rw [D.h_eq]
  exact D.physical.elliptic.positive x (mem_univ _)

theorem auxiliary (D : CutoffInput p) : Inversion.Metric D.g :=
  ⟨D.smooth_metric,D.positive⟩

theorem physical (D : CutoffInput p) : Inversion.Metric D.h :=
  ⟨D.physical_smooth.1,physical_positive D⟩

variable {g : Field} (hg : Inversion.Metric g) (hc : comparison g)
include hg hc

theorem determinant (x : Ambient) : (1/2:ℝ)^3 ≤ (g x).det ∧ (g x).det ≤ 2^3 :=
  (positive_matrix_bounds (Matrix.isHermitian_iff_isSymm.mp (hg.positive x).isHermitian)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun v => by rw [← Parabolic.Graph.form_dot]; exact hc _ _)).2.1

theorem inverse : comparison (Inversion.G g) := by
  intro x v
  have he := (positive_matrix_bounds (Matrix.isHermitian_iff_isSymm.mp (hg.positive x).isHermitian)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun w => by rw [← Parabolic.Graph.form_dot]; exact hc _ _)).2.2 v
  rw [← Parabolic.Graph.form_dot] at he
  norm_num at he
  exact he

theorem density (x : Ambient) : (2:ℝ)^(-(3:ℝ)/2) ≤ J g x ∧ J g x ≤ (2:ℝ)^((3:ℝ)/2) := by
  obtain ⟨ha,hb⟩ := determinant hg hc x
  have hl := Real.sqrt_le_sqrt ha
  have hu := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
    show ((3:ℕ):ℝ)*(1/2)=3/2 by norm_num,one_div,Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← neg_div] at hl
  conv_rhs at hu =>
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
      show ((3:ℕ):ℝ)*(1/2)=3/2 by norm_num]
  exact ⟨hl,hu⟩

omit hg in
/-- Resolve all other tensor slots in orthonormal coordinates.
Changing this remaining slot costs at most √2 in each direction.
Use the same result with the inverse metric for a covariant slot. -/
theorem slot {ι : Type*} [Fintype ι] (x : Ambient) (v : ι → Ambient) :
    √(∑ i, Continuity.length (g x) (v i) ^ 2) ≤ √2 * √(∑ i, ‖v i‖ ^ 2) ∧
    √(∑ i, ‖v i‖ ^ 2) ≤ √2 * √(∑ i, Continuity.length (g x) (v i) ^ 2) := by
  have he (i : ι) : Continuity.length (g x) (v i)^2 = form (g x) (v i) (v i) :=
    Real.sq_sqrt ((by positivity : 0 ≤ (1/2:ℝ) * ‖v i‖ ^ 2).trans (hc x _).1)
  constructor
  · rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Finset.mul_sum]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => (he i).trans_le (hc x _).2)
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Finset.mul_sum]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by rw [he i]; linarith only [(hc x (v i)).1])

theorem measure :
    volume ≤ ENNReal.ofReal ((2:ℝ)^((3:ℝ)/2)) • Continuity.dV g ∧
    Continuity.dV g ≤ ENNReal.ofReal ((2:ℝ)^((3:ℝ)/2)) • volume := by
  rw [Continuity.dV]
  constructor
  · rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine (withDensity_one (μ := volume)).symm.trans_le (withDensity_mono ?_)
    filter_upwards with x
    change 1 ≤ ENNReal.ofReal ((2:ℝ)^((3:ℝ)/2)) * ENNReal.ofReal (J g x)
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hl := (density hg hc x).1
    rw [neg_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hl
    rw [mul_comm]
    exact ENNReal.one_le_ofReal.mpr ((inv_le_iff_one_le_mul₀ (by positivity)).mp hl)
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (density hg hc x).2)

theorem compare {E : Type*} [NormedAddCommGroup E] (f : Ambient → E) (q : ℝ≥0∞) :
    eLpNorm f q volume ≤ ENNReal.ofReal ((2:ℝ)^(3/(2*q.toReal))) * eLpNorm f q (Continuity.dV g) ∧
    eLpNorm f q (Continuity.dV g) ≤ ENNReal.ofReal ((2:ℝ)^(3/(2*q.toReal))) * eLpNorm f q volume := by
  have he : ENNReal.ofReal ((2:ℝ)^((3:ℝ)/2)) ^ (1 / q).toReal =
      ENNReal.ofReal ((2:ℝ)^(3/(2*q.toReal))) := by
    rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by positivity),← Real.rpow_mul (by norm_num)]
    congr 2
    simp only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc]
  rw [← he]
  exact ⟨eLpNorm_le_of_measure_le_smul (measure hg hc).1,eLpNorm_le_of_measure_le_smul
    (measure hg hc).2⟩

end Curvature.Initial.AuxiliaryMetric
