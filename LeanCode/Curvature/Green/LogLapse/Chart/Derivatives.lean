import Curvature.Green.LogLapse.Chart.Sobolev
import Curvature.Green.LogLapse.Bochner.Trace

/-!
# Differential and Laplacian of a chart cutoff

For `st:global-maximal:lapse-W2`, the harmonic coordinate equations
remove the first-order term of the Laplace operator. The nine remaining
products use the ordered Cartesian second partials of the radial profile.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Matrix
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X IsHarmonicChart laplacian metricMatrix)
open Harmonic.LimitNotation (ε₁)
open RicciCoordinates (part)
open Sobolev (axis)
open Extension.Ball.Density (D₁ D₂ H_apply)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {χ : OpenPartialHomeomorph M X} {p x : M} {ρ : ℝ} {b : M → ℝ} {v : X → ℝ}

theorem laplacian_zero (hg : IsRiemannian I g)
    (hb : ContMDiff I ℝ₀ ∞ b) (hx : x ∉ tsupport b) : laplacian hg b x = 0 := by
  let ξ := chartAt X x
  have ha : ξ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hm : x ∈ ξ.source := mem_chart_source _ _
  have he : b ∘ ξ.symm =ᶠ[𝓝 (ξ x)] (fun _ => 0) := by
    have hc := ξ.continuousAt_symm (ξ.map_source hm)
    have hz := notMem_tsupport_iff_eventuallyEq.mp hx
    rw [← ξ.left_inv hm] at hz
    exact hz.comp_tendsto hc
  rw [← Harmonic.laplace_chart hg ha hm isOpen_univ
    (hb.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn (mem_univ _),
    Harmonic.laplace_local he]
  simp [RicciCoordinates.laplace,part]

theorem harmonic_laplacian (hχ : IsHarmonicChart hg p (4*ρ) ε₁ χ)
    (hb : ContMDiff I ℝ₀ ∞ b) (hv : ContDiff ℝ ∞ v) (hx : x ∈ χ.source)
    (he : v =ᶠ[𝓝 (χ x)] b ∘ χ.symm) :
    laplacian hg b x =
      ∑ i, ∑ j, (metricMatrix χ g (χ x))⁻¹ i j * D₂ v (χ x) i j := by
  have hh (i j : Fin 3) : part i (part j v) (χ x) = D₂ v (χ x) i j :=
    H_apply hv.contDiffAt (axis i) (axis j)
  have hz := Harmonic.gauge_zero hg hχ.atlas hx hχ.harmonic
  have hv₂ : ContDiffOn ℝ 2 v χ.target :=
    (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
  rw [← Harmonic.laplace_chart hg hχ.atlas hx isOpen_univ
    (hb.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn (mem_univ _),
    ← Harmonic.laplace_local he,
    (Harmonic.coordinate_metric hg hχ.atlas).laplace_formula (χ.map_source hx) hv₂]
  simp [RicciCoordinates.raisedGauge,hz,hh]

variable (hχ : IsHarmonicChart hg p (4*ρ) ε₁ χ)
include hχ

theorem inverse_operator_le {y : X} (hy : y ∈ χ.target) :
    ‖euclideanOperator (metricMatrix χ g y)⁻¹‖ ≤ chartScale := by
  let G := metricMatrix χ g y
  have hu : IsUnit G.det :=
    isUnit_iff_ne_zero.mpr ((Harmonic.coordinate_metric hg hχ.atlas).pos y hy).det_pos.ne'
  have hp := zero_lt_one.trans_le one_le_chartScale
  apply ContinuousLinearMap.opNorm_le_bound _ hp.le
  intro u
  let v := euclideanOperator G⁻¹ u
  have he : G.toEuclideanLin v = u := by
    change euclideanOperator G (euclideanOperator G⁻¹ u) = _
    rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _ hu,euclideanOperator_one]
  have hl : chartScale⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp := by
    rw [show G = _ from rfl,Harmonic.metric_quadratic]
    exact (scale_comparison hχ y hy v).1
  rw [matrix_form_inner,he] at hl
  have hh := (inv_mul_le_iff₀ hp).mp (hl.trans (real_inner_le_norm v u))
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · rw [← hv]; positivity
  exact le_of_mul_le_mul_left (by nlinarith only [hh]) hv

theorem inverse_entry_le (hx : x ∈ χ.source) (i j : Fin 3) :
    |(metricMatrix χ g (χ x))⁻¹ i j| ≤ 2 := by
  let A := (metricMatrix χ g (χ x))⁻¹
  have hh : ‖euclideanOperator A‖ ≤ 2 :=
    (inverse_operator_le hχ (χ.map_source hx)).trans chartScale_le
  have he : euclideanOperator A (axis j) i = A i j := by
    rw [euclideanOperator_apply]
    change (A *ᵥ Pi.single j 1) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  change |A i j| ≤ _
  rw [← he,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (((euclideanOperator A).le_opNorm _).trans
    (by rw [Sobolev.norm_axis,mul_one]; exact hh))

theorem laplacian_le (hb : ContMDiff I ℝ₀ ∞ b) (hv : ContDiff ℝ ∞ v)
    (hx : x ∈ χ.source) (he : v =ᶠ[𝓝 (χ x)] b ∘ χ.symm) :
    |laplacian hg b x| ≤ 18 * ‖D₂ v (χ x)‖ := by
  rw [harmonic_laplacian hχ hb hv hx he]
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, 2 * ‖D₂ v (χ x)‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul]
      exact mul_le_mul (inverse_entry_le hχ hx i j)
        ((Real.norm_eq_abs _).ge.trans ((PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _)))
        (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

theorem differential_le (hb : ContMDiff I ℝ₀ ∞ b) (hx : x ∈ χ.source)
    (he : v =ᶠ[𝓝 (χ x)] b ∘ χ.symm) :
    hg.differentialNorm b x ≤ Real.sqrt 2 * ‖D₁ v (χ x)‖ := by
  have hh := ((chart_comparison hχ).covector hg hχ.atlas
    (mem_image_of_mem χ hx) (mvfderiv I b)).2
  rw [χ.left_inv hx,Green.covectorLength_eq hg] at hh
  change Real.sqrt (f hg b x) ^ 2 ≤ _ at hh
  rw [f_eq hg,Real.sqrt_sq (show 0 ≤ z hg b x from hg.differentialNorm_nonneg b x),
    ← gradient_entries hχ.atlas hb (χ.map_source hx) he] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact hh.trans (mul_le_mul_of_nonneg_right chartScale_le (sq_nonneg _))

end Curvature.Green.LogLapse
