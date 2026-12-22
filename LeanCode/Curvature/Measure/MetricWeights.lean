import Curvature.Measure.MetricWeights.Tensors
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Tensor and volume comparison in Cartesian labels

Part 7, `st:fd039-1:metric-weights`. Bound the Borel measure between
two constant multiples of Lebesgue measure and use homogeneity of the
extended norm. There is no integrability assumption and the argument
also gives the essential supremum comparison.
-/

open Filter MeasureTheory
open scoped ENNReal Manifold Real
noncomputable section

namespace Curvature.MetricWeights

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {ι : Type*} [Fintype ι] {r s : ℕ} {g : BilinearField I X} {Q : ℝ}

private theorem scaled (hQ : 0 < Q) (p : ℝ≥0∞) (a b : ℝ) (F : X → ℝ) :
    eLpNorm ((Q ^ a) • F) p (ENNReal.ofReal (Q ^ b) • volume) =
      ENNReal.ofReal (Q ^ (a + b/p.toReal)) * eLpNorm F p volume := by
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.rpow_nonneg hQ.le _),
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hQ _)).ne',
    smul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hQ.le _) ENNReal.toReal_nonneg,
    ← Real.rpow_mul hQ.le, ENNReal.toReal_div, ENNReal.toReal_one, ← mul_div_assoc, mul_one,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hQ.le _), ← Real.rpow_add hQ]

variable (hg : IsRiemannian I g)

include hg

theorem measure_bounds (hQ : 1 ≤ Q) (h : Comparable g Q) :
    ENNReal.ofReal (Q ^ (-(3:ℝ)/2)) • (volume : Measure X) ≤ measure g ∧
    measure g ≤ ENNReal.ofReal (Q ^ (3/2:ℝ)) • (volume : Measure X) := by
  rw [← withDensity_const, ← withDensity_const, measure]
  exact ⟨withDensity_mono (.of_forall fun x =>
    ENNReal.ofReal_le_ofReal (matrix_bounds hg hQ h x).1),
    withDensity_mono (.of_forall fun x =>
      ENNReal.ofReal_le_ofReal (matrix_bounds hg hQ h x).2.1)⟩

theorem extended (hQ : 1 ≤ Q) (h : Comparable g Q) (U : X → ι → Tensor X r s)
    (p : ℝ≥0∞) :
    let P := Q ^ ((↑(r+s) : ℝ)/2 + 3/(2*p.toReal))
    ENNReal.ofReal P⁻¹ * eLpNorm (fun x => cartesian (U x)) p volume ≤
      eLpNorm (fun x => length hg x (U x)) p (measure g) ∧
    eLpNorm (fun x => length hg x (U x)) p (measure g) ≤
      ENNReal.ofReal P * eLpNorm (fun x => cartesian (U x)) p volume := by
  let a := (↑(r+s) : ℝ)/2
  let F (x : X) := cartesian (U x)
  have hp := zero_lt_one.trans_le hQ
  obtain ⟨hl,hu⟩ := measure_bounds hg hQ h
  have hlo := scaled hp p (-a) (-3/2) F
  have hup := scaled hp p a (3/2) F
  rw [show -a + -3/2/p.toReal = -(a + 3/(2*p.toReal)) by ring,
    Real.rpow_neg hp.le (a + 3/(2*p.toReal))] at hlo
  rw [show (3:ℝ)/2/p.toReal = 3/(2*p.toReal) by ring] at hup
  constructor
  · refine (hlo.symm.trans_le (eLpNorm_mono_measure _ hl)).trans (eLpNorm_mono_real ?_)
    intro x
    have hn : 0 ≤ F x := Real.sqrt_nonneg _
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    exact (pointwise hg hQ h x (U x)).1
  · refine (eLpNorm_mono_measure _ hu).trans ((eLpNorm_mono_real ?_).trans_eq hup)
    intro x
    rw [Real.norm_of_nonneg (show 0 ≤ length hg x (U x) from Real.sqrt_nonneg _)]
    exact (pointwise hg hQ h x (U x)).2

/-- All conclusions with the real exponent and the given Borel family.
The two extended norms may be infinite. -/
theorem metric_weights (hQ : 1 ≤ Q) (h : Comparable g Q) {U : X → ι → Tensor X r s}
    (hu : Borel U) {p : ℝ} (hp : 1 ≤ p) :
    let P := Q ^ ((↑(r+s) : ℝ)/2 + 3/(2*p))
    let F (x : X) := cartesian (U x)
    let G (x : X) := length hg x (U x)
    hg.volumeMeasure b₃ = measure g ∧ Measurable (weight g) ∧
    Measurable F ∧ Measurable G ∧
    (∀ x, Q ^ (-(3:ℝ)/2) ≤ weight g x ∧ weight g x ≤ Q ^ (3/2:ℝ) ∧
      ‖euclideanOperator (matrix g x)‖ ≤ Q ∧ ‖euclideanOperator (matrix g x)⁻¹‖ ≤ Q) ∧
    (∀ x, Q ^ (-((↑(r+s) : ℝ)/2)) * F x ≤ G x ∧ G x ≤ Q ^ ((↑(r+s) : ℝ)/2) * F x) ∧
    ENNReal.ofReal P⁻¹ * eLpNorm F (ENNReal.ofReal p) volume ≤
      eLpNorm G (ENNReal.ofReal p) (measure g) ∧
    eLpNorm G (ENNReal.ofReal p) (measure g) ≤
      ENNReal.ofReal P * eLpNorm F (ENNReal.ofReal p) volume := by
  refine ⟨volume_eq hg, (weight_continuous hg).measurable, measurable_cartesian hu,
    measurable_length hg hu, matrix_bounds hg hQ h, fun x => pointwise hg hQ h x (U x), ?_⟩
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hp)] using extended hg hQ h U (ENNReal.ofReal p)

end Curvature.MetricWeights
