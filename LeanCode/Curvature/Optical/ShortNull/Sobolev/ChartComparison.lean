import Curvature.Optical.ShortNull.Slab.Norms
import Curvature.Optical.ShortNull.Sobolev.Tangential

/-!
# Chart comparisons on a short null slab

Lemma `st:short-null:chart`. The section density lies between `C⁻¹` and `C`, so the slab measure
and Lebesgue measure on the closed strip bound each other with this factor. The norms are extended
and the comparison holds for all functions, in particular for the lengths of the derivatives.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull.Slab
open Heat.Plane (X)
open Sobolev (classicalGradient)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C)

local notation "D" => Strip t₀ t₁
local notation "μ₀" => Measure.restrict volume (Strip t₀ t₁)

include S in
theorem comparison_pos : 0 < C := zero_lt_one.trans_le S.one_le

theorem chartMeasure_le : S.chartMeasure ≤ ENNReal.ofReal C • μ₀ := by
  rw [← withDensity_const]
  exact withDensity_mono (StripMagnitude.strip_ae.mono fun z hz =>
    ENNReal.ofReal_le_ofReal (S.ρ_bounds hz).2)

theorem strip_le : μ₀ ≤ ENNReal.ofReal C • S.chartMeasure := by
  rw [chartMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := μ₀)]
  refine withDensity_mono (StripMagnitude.strip_ae.mono fun z hz => ?_)
  rw [Pi.one_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul S.comparison_pos.le,
    ENNReal.one_le_ofReal]
  exact (inv_le_iff_one_le_mul₀' S.comparison_pos).mp (S.ρ_bounds hz).1

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Norms on the slab and on the closed strip, for all exponents and all functions. -/
theorem eLpNorm_comparison {G : Type*} [NormedAddCommGroup G] (W : M → G) (p : ℝ≥0∞) :
    eLpNorm W p S.measure ≤ ENNReal.ofReal (C ^ (p.toReal)⁻¹) * eLpNorm (W ∘ S.Ψ) p μ₀ ∧
      eLpNorm (W ∘ S.Ψ) p μ₀ ≤ ENNReal.ofReal (C ^ (p.toReal)⁻¹) * eLpNorm W p S.measure := by
  rw [(S.eLpNorm_chart W p).1]
  exact ⟨CoordinateDensity.eLpNorm_le_of_measure_le S.comparison_pos S.chartMeasure_le _ p,
    CoordinateDensity.eLpNorm_le_of_measure_le S.comparison_pos S.strip_le _ p⟩

/-- The same comparison for the `p`-th powers. -/
theorem power_comparison {G : Type*} [NormedAddCommGroup G] (W : M → G) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal C⁻¹ * eLpNorm W (ENNReal.ofReal p) S.measure ^ p ≤
        eLpNorm (W ∘ S.Ψ) (ENNReal.ofReal p) μ₀ ^ p ∧
      eLpNorm (W ∘ S.Ψ) (ENNReal.ofReal p) μ₀ ^ p ≤
        ENNReal.ofReal C * eLpNorm W (ENNReal.ofReal p) S.measure ^ p := by
  have hC := S.comparison_pos
  have key {a b : ℝ≥0∞} (h : a ≤ ENNReal.ofReal (C ^ p⁻¹) * b) :
      a ^ p ≤ ENNReal.ofReal C * b ^ p := by
    refine (ENNReal.rpow_le_rpow h hp.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
      Real.rpow_inv_rpow hC.le hp.ne']
  have h := S.eLpNorm_comparison W (ENNReal.ofReal p)
  rw [ENNReal.toReal_ofReal hp.le] at h
  refine ⟨?_,key h.2⟩
  rw [ENNReal.ofReal_inv_of_pos hC,ENNReal.inv_mul_le_iff (by simpa using hC) ENNReal.ofReal_ne_top]
  exact key h.1

variable {𝕜 : Type*} [RCLike 𝕜] {f : M → 𝕜}

/-- The time derivative in the chart is bounded by `Lf`, since the lapse is at most one. -/
theorem time_norm (f : M → 𝕜) (p : ℝ≥0∞) :
    eLpNorm (fun z => fderivWithin ℝ (f ∘ S.Ψ) D z ((1,0) : ℝ × X)) p μ₀ ≤
      ENNReal.ofReal (C ^ (p.toReal)⁻¹) * eLpNorm (S.nullRate f) p S.measure := by
  refine le_trans (eLpNorm_mono_ae (StripMagnitude.strip_ae.mono fun z hz => ?_))
    (S.eLpNorm_comparison (S.nullRate f) p).2
  have hn := S.lapse_mem hz
  rw [S.time_rate hz,norm_smul,Real.norm_of_nonneg hn.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hn.2

/-- The spatial gradient in the chart is bounded by the section gradient. -/
theorem spatial_norm (hf : S.Regular f) (p : ℝ≥0∞) :
    eLpNorm (fun z => classicalGradient (fun y => f (S.Ψ (z.1,y))) z.2) p μ₀ ≤
      ENNReal.ofReal (√C * C ^ (p.toReal)⁻¹) * eLpNorm (S.sectionRate f) p S.measure := by
  have hC := S.comparison_pos
  have h := (S.eLpNorm_comparison (S.sectionRate f) p).2
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← Real.enorm_of_nonneg (Real.sqrt_nonneg C),← eLpNorm_const_smul]
  refine eLpNorm_mono_ae (StripMagnitude.strip_ae.mono fun z hz => ?_)
  have h₀ : 0 ≤ √C * S.sectionRate f (S.Ψ z) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change _ ≤ ‖√C * S.sectionRate f (S.Ψ z)‖
  rw [Real.norm_of_nonneg h₀]
  refine (sq_le_sq₀ (norm_nonneg _) h₀).mp ?_
  rw [mul_pow,Real.sq_sqrt hC.le]
  exact (S.section_bounds hf hz).1

/-- Lemma `st:short-null:chart`. The derivatives at the caps are one-sided. -/
theorem chart_comparisons (hf : S.Regular f) :
    (∀ z ∈ D, C⁻¹ ≤ S.ρ z ∧ S.ρ z ≤ C) ∧
    (∀ z ∈ D, fderivWithin ℝ (f ∘ S.Ψ) D z ((1,0) : ℝ × X) =
      lapse I g t (S.Ψ z) • S.nullRate f (S.Ψ z)) ∧
    (∀ z ∈ D, ‖classicalGradient (fun y => f (S.Ψ (z.1,y))) z.2‖ ^ 2 ≤
        C * S.sectionRate f (S.Ψ z) ^ 2 ∧
      S.sectionRate f (S.Ψ z) ^ 2 ≤
        C * ‖classicalGradient (fun y => f (S.Ψ (z.1,y))) z.2‖ ^ 2) ∧
    (∀ p : ℝ, 1 ≤ p → ENNReal.ofReal C⁻¹ * eLpNorm f (ENNReal.ofReal p) S.measure ^ p ≤
        eLpNorm (f ∘ S.Ψ) (ENNReal.ofReal p) μ₀ ^ p ∧
      eLpNorm (f ∘ S.Ψ) (ENNReal.ofReal p) μ₀ ^ p ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) S.measure ^ p) ∧
    eLpNorm (f ∘ S.Ψ) 2 μ₀ ≤ ENNReal.ofReal (C ^ (1/2:ℝ)) * eLpNorm f 2 S.measure ∧
    eLpNorm (fun z => fderivWithin ℝ (f ∘ S.Ψ) D z ((1,0) : ℝ × X)) 2 μ₀ ≤
      ENNReal.ofReal (C ^ (1/2:ℝ)) * eLpNorm (S.nullRate f) 2 S.measure ∧
    eLpNorm (fun z => classicalGradient (fun y => f (S.Ψ (z.1,y))) z.2) 2 μ₀ ≤
      ENNReal.ofReal C * eLpNorm (S.sectionRate f) 2 S.measure ∧
    eLpNorm f 6 S.measure ≤ ENNReal.ofReal (C ^ (1/6:ℝ)) * eLpNorm (f ∘ S.Ψ) 6 μ₀ := by
  have hC := S.comparison_pos
  have h₂ : ((2:ℝ≥0∞).toReal)⁻¹ = (1/2:ℝ) := by rw [ENNReal.toReal_ofNat,one_div]
  have h₆ : ((6:ℝ≥0∞).toReal)⁻¹ = (1/6:ℝ) := by rw [ENNReal.toReal_ofNat,one_div]
  refine ⟨fun z hz => S.ρ_bounds hz,fun z hz => S.time_rate hz f,
    fun z hz => S.section_bounds hf hz,
    fun p hp => S.power_comparison f (zero_lt_one.trans_le hp),?_,?_,?_,?_⟩
  · rw [← h₂]
    exact (S.eLpNorm_comparison f 2).2
  · rw [← h₂]
    exact S.time_norm f 2
  · have h := S.spatial_norm hf 2
    rwa [h₂,← Real.sqrt_eq_rpow,Real.mul_self_sqrt hC.le] at h
  · rw [← h₆]
    exact (S.eLpNorm_comparison f 6).1

end Curvature.Optical.ShortNull.Slab
