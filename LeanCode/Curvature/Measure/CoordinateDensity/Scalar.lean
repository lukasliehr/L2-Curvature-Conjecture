import Curvature.Measure.CoordinateDensity.Cartesian
import Curvature.Measure.ChartDensity.Induced
import Curvature.Measure.Transport

/-!
# Volume and scalar norms in a global chart

For `st:fm145-1:coordinate-density`. A diffeomorphism `Φ : ℝᵈ → P` carries the
Lebesgue measure with the density of `Φ* g` to the metric volume of `P`. The two
density bounds then compare all extended `Lᵖ` norms, without any measurability
of the function and including the essential supremum.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Manifold Real
noncomputable section

namespace Curvature.CoordinateDensity

section Measures

variable {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {μ ν : Measure α} {Q : ℝ}

/-- Monotonicity of the extended norm under domination of the measure. -/
theorem eLpNorm_le_of_measure_le (hQ : 0 < Q) (h : μ ≤ ENNReal.ofReal Q • ν) (f : α → G)
    (p : ℝ≥0∞) : eLpNorm f p μ ≤ ENNReal.ofReal (Q ^ (p.toReal)⁻¹) * eLpNorm f p ν := by
  refine (eLpNorm_mono_measure f h).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hQ).ne', smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg hQ.le ENNReal.toReal_nonneg, one_div, ENNReal.toReal_inv]

end Measures

variable {d : ℕ} {C : ℝ}

section Cartesian

variable {h : BilinearField (𝓡 d) (X d)}

/-- Lebesgue measure with the density of the metric `h`. -/
def measure (h : BilinearField (𝓡 d) (X d)) : Measure (X d) :=
  volume.withDensity fun y => ENNReal.ofReal (density h y)

variable (hs : ∀ y u v, h y u v = h y v u) (hC : 1 ≤ C) (hb : Comparable h C)
include hs hC hb

theorem measure_le : measure h ≤ ENNReal.ofReal (C ^ ((d : ℝ) / 2)) • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun y =>
    ENNReal.ofReal_le_ofReal (matrix_bounds hs hC hb y).1.2)

theorem volume_le : volume ≤ ENNReal.ofReal (C ^ ((d : ℝ) / 2)) • measure h := by
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) ((d : ℝ) / 2)
  rw [measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure (X d)))]
  refine withDensity_mono (.of_forall fun y => ?_)
  rw [Pi.one_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hp.le, ENNReal.one_le_ofReal]
  have hl := (matrix_bounds hs hC hb y).1.1
  rw [neg_div, Real.rpow_neg (zero_le_one.trans hC)] at hl
  exact (inv_le_iff_one_le_mul₀' hp).mp hl

end Cartesian

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (X d) H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {g : BilinearField I P} (hg : IsRiemannian I g) (Φ : Diffeomorph (𝓡 d) I (X d) P ∞)

/-- The coordinate metric `Φ* g`. -/
def pullback (g : BilinearField I P) (Φ : Diffeomorph (𝓡 d) I (X d) P ∞) :
    BilinearField (𝓡 d) (X d) := inducedField (𝓡 d) I Φ g

omit [IsManifold I ∞ P] in
theorem pullback_apply (y u v : X d) :
    pullback g Φ y u v = g (Φ y) (mfderiv (𝓡 d) I Φ y u) (mfderiv (𝓡 d) I Φ y v) := rfl

include hg

theorem pullback_riemannian : IsRiemannian (𝓡 d) (pullback g Φ) := by
  have hi (y : X d) : Function.Injective (mfderiv (𝓡 d) I Φ y) :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) y).injective
  exact ⟨smooth_inducedField hg.toSmoothMetric (Φ.mdifferentiable (by simp))
    (chartExtensions_of_smooth Φ.contMDiff)
    (inducedField_nondegenerate_of_positive hg.positive hi),
    fun y v hv => hg.positive _ _ ((map_ne_zero_iff _ (hi y)).mpr hv)⟩

variable [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (X d))

/-- The chart measure is the Lebesgue measure with density `√(det Φ* g)`. -/
theorem measurePreserving :
    MeasurePreserving Φ (measure (pullback g Φ)) (hg.volumeMeasure b) := by
  have h := Transport.metric_volume Φ (pullback_riemannian hg Φ).toSmoothMetric
    hg.toSmoothMetric rfl (basis d) b
  rwa [volume_eq (pullback_riemannian hg Φ)] at h

theorem eLpNorm_chart {G : Type*} [NormedAddCommGroup G] (f : P → G) (p : ℝ≥0∞) :
    eLpNorm (f ∘ Φ) p (measure (pullback g Φ)) = eLpNorm f p (hg.volumeMeasure b) := by
  have hm : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  rw [← (measurePreserving hg Φ b).map_eq, hm.eLpNorm_map_measure]

variable (hC : 1 ≤ C) (hb : Comparable (pullback g Φ) C)
include hC hb

/-- The chart and the manifold have the same null sets. -/
theorem ae_iff {q : P → Prop} :
    (∀ᵐ x ∂hg.volumeMeasure b, q x) ↔ ∀ᵐ y : X d, q (Φ y) := by
  have hs := (pullback_riemannian hg Φ).symm
  have hm : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  rw [← (measurePreserving hg Φ b).map_eq, hm.ae_map_iff]
  exact ⟨fun h => (Measure.absolutelyContinuous_of_le_smul (volume_le hs hC hb)).ae_le h,
    fun h => (Measure.absolutelyContinuous_of_le_smul (measure_le hs hC hb)).ae_le h⟩

/-- Passage from the chart to the manifold, for every exponent. -/
theorem eLpNorm_le {G : Type*} [NormedAddCommGroup G] (f : P → G) (p : ℝ≥0∞) :
    eLpNorm f p (hg.volumeMeasure b) ≤
      ENNReal.ofReal (C ^ ((d : ℝ) / (2 * p.toReal))) * eLpNorm (f ∘ Φ) p volume := by
  have hp := zero_lt_one.trans_le hC
  have h := eLpNorm_le_of_measure_le (Real.rpow_pos_of_pos hp _)
    (measure_le (pullback_riemannian hg Φ).symm hC hb) (f ∘ Φ) p
  rwa [eLpNorm_chart hg Φ b, ← Real.rpow_mul hp.le, ← div_eq_mul_inv, div_div] at h

/-- Passage from the manifold to the chart, for every exponent. -/
theorem eLpNorm_comp_le {G : Type*} [NormedAddCommGroup G] (f : P → G) (p : ℝ≥0∞) :
    eLpNorm (f ∘ Φ) p volume ≤
      ENNReal.ofReal (C ^ ((d : ℝ) / (2 * p.toReal))) * eLpNorm f p (hg.volumeMeasure b) := by
  have hp := zero_lt_one.trans_le hC
  have h := eLpNorm_le_of_measure_le (Real.rpow_pos_of_pos hp _)
    (volume_le (pullback_riemannian hg Φ).symm hC hb) (f ∘ Φ) p
  rwa [eLpNorm_chart hg Φ b, ← Real.rpow_mul hp.le, ← div_eq_mul_inv, div_div] at h

end Curvature.CoordinateDensity
