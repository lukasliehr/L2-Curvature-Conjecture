import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Curvature.Sobolev.WeakDerivative

/-!
# Quadratic absorption, interval calculus, bilinear paths and densities

Part 17, `st:xb-175:young`, Part 16, `st:xb-156:interval-ftc` and `st:xb-154:norm-paths`,
and Part 2, `st:fe007-2:density`. Derivatives along an interval are taken within it, which
covers the interior and the one-sided derivatives at included endpoints together.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature

/-- **Lemma `st:xb-175:young`.** The signs of `x,y,C` play no role. -/
theorem quadratic_young (x y C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    C * x * y ≤ δ * x^2 + C^2 * y^2 / (4*δ) := by
  have h : δ * x^2 + C^2 * y^2 / (4*δ) - C * x * y = (2*δ*x - C*y)^2 / (4*δ) := by
    field_simp
    ring
  have := div_nonneg (sq_nonneg (2*δ*x - C*y)) (by positivity : 0 ≤ 4*δ)
  linarith

/-- **Lemma `st:xb-156:interval-ftc`.** Either orientation, and `a = b`. -/
theorem interval_ftc {a b : ℝ} {F G : ℝ → ℝ} (hF : ContinuousOn F (uIcc a b))
    (hG : ContinuousOn G (uIcc a b))
    (h : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt F (G t) t) :
    IntervalIntegrable G volume a b ∧ ∫ t in a..b, G t = F b - F a :=
  ⟨hG.intervalIntegrable, intervalIntegral.integral_eq_sub_of_hasDeriv_right hF
    (fun t ht => (h t ht).hasDerivWithinAt) hG.intervalIntegrable⟩

section Paths
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E × F → G}
    {u : ℝ → E} {v : ℝ → F} {u' : E} {v' : F} {I : Set ℝ} {t : ℝ}

/-- **Lemma `st:xb-154:norm-paths`**, the product rule within an interval. -/
theorem bilinear_path (hB : IsBoundedBilinearMap ℝ B) (hu : HasDerivWithinAt u u' I t)
    (hv : HasDerivWithinAt v v' I t) :
    HasDerivWithinAt (fun s => B (u s,v s)) (B (u',v t) + B (u t,v')) I t := by
  have h := (hB.hasFDerivAt (u t,v t)).comp_hasDerivWithinAt t (hu.prodMk hv)
  rwa [hB.deriv_apply, add_comm] at h

/-- The same formula at an interior point, with two-sided derivatives. -/
theorem bilinear_path_interior (hB : IsBoundedBilinearMap ℝ B) (hI : I ∈ 𝓝 t)
    (hu : HasDerivWithinAt u u' I t) (hv : HasDerivWithinAt v v' I t) :
    HasDerivAt (fun s => B (u s,v s)) (B (u',v t) + B (u t,v')) t :=
  (bilinear_path hB hu hv).hasDerivAt hI

/-- **Lemma `st:xb-154:norm-paths`**, compact paths. -/
theorem compact_path {G : Type*} [NormedAddCommGroup G] {a b : ℝ} {w : Icc a b → G}
    (hw : Continuous w) : (∃ M, ∀ t, ‖w t‖ ≤ M) ∧ StronglyMeasurable w := by
  refine ⟨?_, hw.stronglyMeasurable⟩
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hw.norm.continuousOn
  exact ⟨M, fun t => hM (mem_image_of_mem _ (mem_univ t))⟩

end Paths

section Density
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

/-- The measure with a real density. -/
def weighted (μ : Measure X) (ρ : X → ℝ) : Measure X := μ.withDensity fun x => ENNReal.ofReal (ρ x)

/-- **Lemma `st:fe007-2:density`.** Positivity is used only for the null sets. -/
theorem positive_density (hρ : Measurable ρ) (h₀ : ∀ x, 0 < ρ x) :
    (∀ s, weighted μ ρ s = 0 ↔ μ s = 0) ∧
    (∀ H : X → ℝ≥0∞, Measurable H →
      ∫⁻ x, H x ∂weighted μ ρ = ∫⁻ x, ENNReal.ofReal (ρ x) * H x ∂μ) ∧
    (∀ w : X → ℝ, (Integrable w (weighted μ ρ) ↔ Integrable (fun x => ρ x * w x) μ) ∧
      ∫ x, w x ∂weighted μ ρ = ∫ x, ρ x * w x ∂μ) ∧
    ∀ σ : X → ℝ, ρ =ᵐ[μ] σ → weighted μ σ = weighted μ ρ := by
  have hm : Measurable fun x => ENNReal.ofReal (ρ x) := hρ.ennreal_ofReal
  have ht : ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hr (x : X) : (ENNReal.ofReal (ρ x)).toReal = ρ x := ENNReal.toReal_ofReal (h₀ x).le
  refine ⟨fun s => ⟨fun h => ?_, fun h => ?_⟩, fun H hH => ?_, fun w => ⟨?_,?_⟩, fun σ hσ => ?_⟩
  · exact withDensity_absolutelyContinuous' hm.aemeasurable
      (.of_forall fun x => (ENNReal.ofReal_pos.mpr (h₀ x)).ne') h
  · exact withDensity_absolutelyContinuous μ _ h
  · exact lintegral_withDensity_eq_lintegral_mul μ hm hH
  · simpa only [hr, smul_eq_mul, weighted] using
      integrable_withDensity_iff_integrable_smul' (g := w) hm ht
  · simpa only [hr, smul_eq_mul, weighted] using
      integral_withDensity_eq_integral_toReal_smul hm ht w
  · refine withDensity_congr_ae ?_
    filter_upwards [hσ] with x hx
    rw [hx]

end Density

end Curvature
