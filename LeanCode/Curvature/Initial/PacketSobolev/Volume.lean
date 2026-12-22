import Curvature.Initial.PacketInput.Estimates
import Curvature.Analysis.PositiveMatrix

/-!
# Comparing Cartesian and geometric norms

For `st:scalar-assembly:selected-packet:words`, use the ellipticity
of the actual cap metric for both directions of measure comparison.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketSobolev
open Angular (Sphere Space)
open PacketInput (Parameters Input H2real)
open DiagonalCaps (Geometry H1real)
open Sobolev (L2Class Hs axis)

theorem density (G : Geometry) (x : Space) :
    1/4 ≤ √(G.g x).det ∧ √(G.g x).det ≤ 4 := by
  obtain ⟨hl,hu⟩ := (positive_matrix_bounds (Matrix.isHermitian_iff_isSymm.mp
    (G.positive x).isHermitian) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun v => by rw [← Parabolic.Graph.form_dot]; exact G.elliptic _ _)).2.1
  exact ⟨Real.le_sqrt_of_sq_le (by linarith),Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩⟩

theorem volume_compare (G : Geometry) :
    volume ≤ (4:ℝ≥0∞) • G.volumeG ∧ G.volumeG ≤ (4:ℝ≥0∞) • volume := by
  rw [G.volume_eq,Continuity.dV]
  constructor
  · rw [← withDensity_smul' _ _ (by norm_num)]
    refine (withDensity_one (μ := volume)).symm.trans_le (withDensity_mono ?_)
    filter_upwards with x
    change 1 ≤ (4:ℝ≥0∞) * ENNReal.ofReal (√(G.g x).det)
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.one_le_ofReal.mpr (by linarith [(density G x).1])
  · rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun x =>
      (ENNReal.ofReal_le_ofReal (density G x).2).trans_eq (by norm_num))

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

theorem compare {μ ν : Measure Space} (h : μ ≤ (4:ℝ≥0∞) • ν) (hp : 1 ≤ p) (f : Space → E) :
    eLpNorm f p μ ≤ 4 * eLpNorm f p ν := by
  refine (eLpNorm_le_of_measure_le_smul h).trans (mul_le_mul_left ?_ _)
  have he : (1 / p).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one,one_div]; exact ENNReal.inv_le_one.mpr hp)
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 4) he).trans_eq
    (ENNReal.rpow_one _)

theorem to_metric (G : Geometry) (hp : 1 ≤ p) (f : Space → E) :
    eLpNorm f p G.volumeG ≤ 4 * eLpNorm f p volume :=
  compare (volume_compare G).2 hp f

theorem to_cartesian (G : Geometry) (hp : 1 ≤ p) (f : Space → E) :
    eLpNorm f p volume ≤ 4 * eLpNorm f p G.volumeG :=
  compare (volume_compare G).1 hp f

end Curvature.Initial.PacketSobolev
