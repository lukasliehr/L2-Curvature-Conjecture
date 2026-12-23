import Curvature.Connection.Temporal.ChartEnergy
import Curvature.Elliptic.ScalarChart.Laplacian
import Curvature.LeafHessian.Frame
import Curvature.LeafHessian.Poisson

/-!
# Energy bounds in a global chart

For `st:fd154-3:smooth-hessians`. In a global chart with comparison constant two the matrix of a
smooth metric satisfies the hypotheses of the scalar chart estimates. The classical equation on the
leaf becomes the weak equation in the chart, and the energy bound and the fourth norm return to the
leaf with the comparison of the scalar and covector norms.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Matrix.Norms.Frobenius Topology
noncomputable section

namespace Curvature.ProductSlab.ProductSource

open Connection.Temporal.ChartEnergy (chart_energy)
open GlobalChart (metric)
open Harmonic (X gram_metricMatrix laplacian metricMatrix smooth_metricMatrix volumeMeasure)
open LeafHessian (laplacian_continuous length_differential)
open LeafInverse (coords coords_differential coords_norms globalChart globalChart_atlas matrix_pos
  scalar_norms)
open MetricWeights (Comparable)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

/-- Two bounds with real factors compose. -/
theorem ofReal_scale {a b c : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (h : a ≤ ENNReal.ofReal x * b)
    (h' : b ≤ ENNReal.ofReal y * c) : a ≤ ENNReal.ofReal (x*y) * c := by
  refine (h.trans (mul_le_mul_right h' _)).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hx]

/-- Two bounds by multiples of one quantity add up. -/
theorem ofReal_add_scale {a b c : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : a ≤ ENNReal.ofReal x * c) (h' : b ≤ ENNReal.ofReal y * c) :
    a + b ≤ ENNReal.ofReal (x+y) * c := by
  rw [ENNReal.ofReal_add hx hy,add_mul]
  exact add_le_add h h'

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞) (hg : IsRiemannian I g)
    (hc : Comparable (metric g z) 2)
include hg hc

/-- The metric in the global chart is a metric for the scalar chart estimates. -/
theorem chart_metric : Elliptic.ScalarChart.Metric (metricMatrix (globalChart z) g) where
  smooth := contDiffOn_univ.mp (smooth_metricMatrix hg (globalChart_atlas z))
  symmetric x := by
    have h := (matrix_pos z hg x).isHermitian
    rw [Matrix.isHermitian_iff_isSymm] at h
    rw [← gram_metricMatrix]
    exact h
  bounds x v := by
    have h := hc x v
    rw [← ReferenceLapse.form_matrix (metric g z) x v v] at h
    rw [← gram_metricMatrix,one_div]
    exact h

end Chart

/-- The energy bound and the bound in the fourth norm on a leaf with a global chart. -/
theorem leaf_energy : ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M] [MeasurableSpace M]
      [BorelSpace M] [SecondCountableTopology M] (g : BilinearField I M) (hg : IsRiemannian I g)
      (z : Diffeomorph I I M X ∞), Comparable (metric g z) 2 →
    ∀ u : M → ℝ, ContMDiff I ℝ₀ ∞ u → MemLp u 6 (volumeMeasure hg) →
      MemLp (hg.differentialNorm u) 2 (volumeMeasure hg) →
      MemLp (laplacian hg u) (6/5) (volumeMeasure hg) →
      (eLpNorm u 6 (volumeMeasure hg) ≤
          ENNReal.ofReal C * eLpNorm (laplacian hg u) (6/5) (volumeMeasure hg) ∧
        eLpNorm (hg.differentialNorm u) 2 (volumeMeasure hg) ≤
          ENNReal.ofReal C * eLpNorm (laplacian hg u) (6/5) (volumeMeasure hg)) ∧
      (MemLp (laplacian hg u) (12/11) (volumeMeasure hg) → eLpNorm u 4 (volumeMeasure hg) ≤
        ENNReal.ofReal C * eLpNorm (laplacian hg u) (12/11) (volumeMeasure hg)) := by
  obtain ⟨C,hC,h⟩ := chart_energy
  refine ⟨2^2 * (C * 2^(3/2:ℝ)),by positivity,?_⟩
  intro M _ _ _ _ _ _ g hg z hc u hu u₆ u₂ f₁
  haveI : T2Space M := GlobalChart.hausdorff z
  have l₀ : (0:ℝ) ≤ 2^(3/2:ℝ) := by positivity
  have l₁ : (2:ℝ)^(3/2:ℝ) ≤ 2^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have hw : ContDiff ℝ ∞ (u ∘ z.symm) := contMDiff_iff_contDiff.mp (hu.comp z.symm.contMDiff)
  have hf := laplacian_continuous hg hu
  have hd : classicalGradient (u ∘ z.symm) = coords z (mvfderiv I u) :=
    (coords_differential z hu).symm
  have lift {f : M → ℝ} (hf : Continuous f) {p : ℝ≥0∞} (hp : 1 ≤ p)
      (hm : MemLp f p (volumeMeasure hg)) : MemLp (f ∘ z.symm) p volume :=
    ⟨(hf.comp z.symm.continuous).aestronglyMeasurable,
      (scalar_norms z hg one_le_two hc f hp).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hm.2)⟩
  have hD := coords_norms z hg one_le_two hc (mvfderiv I u) (p := 2) one_le_two
  rw [← hd,length_differential hg] at hD
  have w₂ : MemLp (classicalGradient (u ∘ z.symm)) 2 volume :=
    ⟨(Sobolev.classicalGradient_continuous (hw.of_le (by simp))).aestronglyMeasurable,
      hD.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u₂.2)⟩
  have h₆₅ : (1:ℝ≥0∞) ≤ 6/5 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have h₁₂ : (1:ℝ≥0∞) ≤ 12/11 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  obtain ⟨e₁,e₂⟩ := h _ _ _ (chart_metric z hg hc) hw (lift hu.continuous (by norm_num) u₆) w₂
    (Elliptic.ScalarChart.leaf_tests hg (globalChart_atlas z) rfl (chart_metric z hg hc) hu)
    (lift hf h₆₅ f₁)
  -- the source in the chart costs `2^(3/2)`, the return at most `4`
  have back {a b : ℝ≥0∞} {p : ℝ≥0∞} (hp : 1 ≤ p) (h₁ : a ≤ ENNReal.ofReal (2^2) * b)
      (h₂ : b ≤ ENNReal.ofReal C * eLpNorm (laplacian hg u ∘ z.symm) p volume) :
      a ≤ ENNReal.ofReal (2^2 * (C * 2^(3/2:ℝ))) *
        eLpNorm (laplacian hg u) p (volumeMeasure hg) :=
    ofReal_scale (by norm_num) h₁ (ofReal_scale hC.le h₂ (scalar_norms z hg one_le_two hc _ hp).1)
  have value (p : ℝ≥0∞) (hp : 1 ≤ p) : eLpNorm u p (volumeMeasure hg) ≤
      ENNReal.ofReal (2^2) * eLpNorm (u ∘ z.symm) p volume :=
    (scalar_norms z hg one_le_two hc u hp).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal l₁) _)
  refine ⟨⟨back h₆₅ (value 6 (by norm_num)) (le_self_add.trans e₁),
    back h₆₅ hD.2 (le_add_self.trans e₁)⟩,fun f₂ => ?_⟩
  exact back h₁₂ (value 4 (by norm_num)) (e₂ (lift hf h₁₂ f₂))

end Curvature.ProductSlab.ProductSource
