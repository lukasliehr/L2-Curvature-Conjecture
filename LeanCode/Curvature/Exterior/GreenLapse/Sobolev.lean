import Curvature.Exterior.GreenLapse.Metric
import Curvature.Exterior.Polar
import Curvature.Green.Energy.Chain
import Curvature.Sobolev.ThreeSmooth

/-!
# Sobolev and volume constants on the global chart

For `st:fd094-1:green-lapse` the Sobolev bound follows from the
Euclidean compact-test estimate. The two comparison factors are
Λ^(1/4) for scalar L⁶ and Λ^(5/4) for the covector L² norm.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Initial.Local (ambient)
open Parabolic.Graph (Field)
open Hilbert.ManifoldEnergy (SobolevBound tests smooth compact)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

def sobolevCost (Λ : ℝ) := Λ ^ (3/2:ℝ) * Sobolev.S₃
def volumeCost (Λ : ℝ) := Λ ^ (3/2:ℝ) * (4 * π / 3)

theorem sobolevCost_pos {Λ : ℝ} (h : 1 ≤ Λ) : 0 < sobolevCost Λ :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _) Sobolev.S₃_pos

theorem volumeCost_pos {Λ : ℝ} (h : 1 ≤ Λ) : 0 < volumeCost Λ := by
  unfold volumeCost
  positivity

namespace Metric
variable {Λ : ℝ} {g : Field} (h : Metric Λ g)
include h

theorem six_comparison (u : X → ℝ) :
    let k := ENNReal.ofReal (Λ ^ (1/4:ℝ))
    eLpNorm u 6 (volumeMeasure h.riemannian) ≤ k * eLpNorm u 6 volume ∧
    eLpNorm u 6 volume ≤ k * eLpNorm u 6 (volumeMeasure h.riemannian) := by
  have he := h.comparison.scalar h.riemannian chart MeasurableSet.univ.nullMeasurableSet u 6
  rw [Measure.restrict_univ,show OpenPartialHomeomorph.refl X '' univ = univ from image_id _,
    Measure.restrict_univ,show 3/(2*(6:ℝ≥0∞).toReal) = 1/4 by norm_num] at he
  exact he

theorem two_comparison (u : X → ℝ) :
    let k := ENNReal.ofReal (Λ ^ (5/4:ℝ))
    eLpNorm (h.riemannian.differentialNorm u) 2 (volumeMeasure h.riemannian) ≤
      k * eLpNorm (classicalGradient u) 2 volume ∧
    eLpNorm (classicalGradient u) 2 volume ≤
      k * eLpNorm (h.riemannian.differentialNorm u) 2 (volumeMeasure h.riemannian) := by
  have he := h.comparison.covector_l2 h.riemannian chart MeasurableSet.univ.nullMeasurableSet
    (mvfderiv I u)
  rw [Measure.restrict_univ,show OpenPartialHomeomorph.refl X '' univ = univ from image_id _,
    Measure.restrict_univ,entries,
    show Green.covectorLength (ambient g) (mvfderiv I u) = h.riemannian.differentialNorm u
      from funext (Green.LapseEnergy.energy_length _ _)] at he
  exact he

theorem sobolev : SobolevBound h.riemannian (sobolevCost Λ) := by
  have hΛ := zero_lt_one.trans_le h.one
  have hs := sobolevCost_pos h.one
  refine Green.Energy.standing_iff.mpr ⟨hs.le,fun t => ?_⟩
  have ht := Sobolev.sobolev_three_smooth
    ((contMDiff_iff_contDiff.mp (Hilbert.ManifoldEnergy.smooth t)).of_le (by simp)) (compact t)
  have he : Λ^(1/4:ℝ) * (Sobolev.S₃ * Λ^(5/4:ℝ)) = sobolevCost Λ := by
    rw [mul_left_comm,← Real.rpow_add hΛ,show (1/4:ℝ)+5/4=3/2 by norm_num,mul_comm]
    rfl
  have hb : eLpNorm t.val 6 (volumeMeasure h.riemannian) ≤ ENNReal.ofReal (sobolevCost Λ) *
      eLpNorm (Green.covectorLength (ambient g) (mvfderiv I t.val)) 2
        (volumeMeasure h.riemannian) := by
    rw [show Green.covectorLength (ambient g) (mvfderiv I t.val) =
      h.riemannian.differentialNorm t.val from funext (Green.LapseEnergy.energy_length _ _)]
    refine ((h.six_comparison t.val).1.trans (mul_le_mul_right (ht.trans
      (mul_le_mul_right (h.two_comparison t.val).2 _)) _)).trans_eq ?_
    rw [← he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul Sobolev.S₃_pos.le,
      mul_assoc,mul_assoc]
  have hi := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Green.Energy.test_mem t h.riemannian).2.ne) hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le] at hi

theorem volume_ball (x : X) {r : ℝ} (hr : 0 < r) :
    volumeMeasure h.riemannian (Metric.ball x r) ≤ ENNReal.ofReal (volumeCost Λ * r^3) := by
  have hd (y : X) : Real.sqrt (g y).det ≤ Λ ^ (3/2:ℝ) := by
    have hh := (h.comparison.density h.riemannian chart
      (show y ∈ OpenPartialHomeomorph.refl X '' univ from ⟨y,mem_univ _,rfl⟩)).2
    have eq : Harmonic.metricMatrix (OpenPartialHomeomorph.refl X) (ambient g) y = g y := by
      rw [Harmonic.metricMatrix,ambient,Temporal.Interior.coefficients_refl]
      ext i j
      exact RicciCoordinates.form_axis (g y) i j
    rw [eq] at hh
    exact hh
  rw [h.volume_eq,Initial.Continuity.dV,withDensity_apply _ measurableSet_ball]
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hd y)).trans_eq ?_
  have hb := ball_volume (Or.inr rfl) x hr
  have he := hb.2.2
  rw [if_neg (by decide : (3:ℕ) ≠ 2)] at he
  rw [setLIntegral_const,volumeCost,mul_assoc,← he,ENNReal.ofReal_mul
    (Real.rpow_nonneg (zero_le_one.trans h.one) _),Measure.real,ENNReal.ofReal_toReal hb.2.1.ne]

end Metric
end Curvature.Exterior.GreenLapse
