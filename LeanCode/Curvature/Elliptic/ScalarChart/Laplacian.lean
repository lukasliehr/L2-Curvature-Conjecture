import Curvature.Elliptic.ScalarChart.Expression
import Curvature.Green.LogLapse.Bochner.Trace
import Curvature.Initial.Local.Ambient

/-!
# From the leaf Laplacian to scalar chart tests

Part 7, `st:fe038-1:laplace-tests`. A chart metric is the coordinate matrix of a smooth
Riemannian metric on `ℝ³`. The trace of its Levi-Civita Hessian is the divergence of the
gradient, hence the divergence form operator with the coefficients `q = ρ g⁻¹`. On smooth
functions this is `A_g u`, and the weak equation follows from the coordinate expression.
The version in a chart of a manifold uses only that the chart is onto `ℝ³`.
-/

open Filter MeasureTheory Set Matrix Manifold IsManifold
open scoped ContDiff Distributions Matrix.Norms.Frobenius RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open DivCurl (Frame tensorBlock)
open Harmonic (metricMatrix)
open Initial.Local (ambient SmoothData)
open Sobolev (classicalGradient axis)

local notation "I" => 𝓘(ℝ,Point)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {g : Field Mat} {u v : Field ℝ}

/-- The weak pairing written with both indices. -/
theorem flux_pairing (g : Field Mat) (D W : Point) (x : Point) :
    ⟪euclideanOperator (q g x) D, W⟫ = ∑ b, ∑ a, q g x b a * D a * W b := by
  rw [real_inner_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Real.inner_apply, mul_comm, ← Finset.sum_mul]
  rfl

namespace Metric
variable (hg : Metric g)
include hg

/-- The metric tensor on the leaf `ℝ³` with the coordinate matrix `g`. -/
theorem riemannian : IsRiemannian I (ambient g) :=
  (show SmoothData g g from ⟨hg.smooth, hg.smooth, hg.positive, hg.symmetric⟩).riemannian

omit hg in
theorem _root_.Curvature.Elliptic.ScalarChart.ambient_matrix (g : Field Mat) :
    metricMatrix (OpenPartialHomeomorph.refl Point) (ambient g) = g := by
  funext y
  rw [metricMatrix, ambient, Temporal.Interior.coefficients_refl]
  ext i j
  exact RicciCoordinates.form_axis (g y) i j

/-- Absolute convergence and the weak equation against an unbundled compact smooth test. -/
theorem test_classical (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Integrable (fun x => ∑ a, ∑ b, q g x a b * classicalGradient u x a * classicalGradient v x b) ∧
    Integrable (fun x => ρ g x * classical g u x * v x) ∧
    (∫ x, ∑ a, ∑ b, q g x a b * classicalGradient u x a * classicalGradient v x b) =
      -(∫ x, ρ g x * classical g u x * v x) := by
  let φ : Test ⊤ := ⟨v, hv, hc, subset_univ _⟩
  have he := hg.test_expression (smooth_gradient hu) (smooth_hessian hu) φ
  have hs (x : Point) : ⟪euclideanOperator (q g x) (classicalGradient u x), classicalGradient φ x⟫ =
      ∑ a, ∑ b, q g x a b * classicalGradient u x a * classicalGradient v x b := by
    rw [flux_pairing, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(hg.q_symmetric x).apply a b]
    rfl
  simp only [hs] at he
  have hd (w : Field ℝ) (hw : ContDiff ℝ ∞ w) (a : Index) :
      Continuous fun x => classicalGradient w x a :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk (b : Index) : HasCompactSupport fun x => classicalGradient v x b :=
    (hc.fderiv ℝ).comp_left (g := fun D : Point →L[ℝ] ℝ => D (axis b)) rfl
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_, ?_, he⟩
  · have hq : Continuous fun x => q g x a b :=
      (RicciCoordinates.coord a b).continuous.comp hg.q_smooth.continuous
    exact ((hq.mul (hd u hu a)).mul (hd v hv b)).integrable_of_hasCompactSupport (hk b).mul_left
  · have hl := hg.expression_local (smooth_gradient hu) (smooth_hessian hu)
    have hr : LocallyIntegrable (fun x => ρ g x * classical g u x) volume :=
      locallyIntegrableOn_univ.mp (Sobolev.locallyIntegrableOn_smul (Ω := ⊤)
        (hl.locallyIntegrableOn _) hg.density_smooth.continuous.continuousOn)
    simpa only [smul_eq_mul, mul_comm (v _)] using
      hr.integrable_smul_left_of_hasCompactSupport hv.continuous hc

end Metric

section Leaf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Point M] [IsManifold I ∞ M]
    {h : BilinearField I M} {χ : OpenPartialHomeomorph M Point} {w : M → ℝ}

/-- In any chart the intrinsic Laplacian is the expression `A_g` of the coordinate matrix. -/
theorem laplacian_chart (hh : IsRiemannian I h) (hχ : χ ∈ maximalAtlas I ∞ M)
    (ht : χ.target = univ) (hm : Metric (metricMatrix χ h)) (hw : ContMDiff I ℝ₀ ∞ w)
    (y : Point) :
    Harmonic.laplacian hh w (χ.symm y) = classical (metricMatrix χ h) (w ∘ χ.symm) y := by
  have hy : y ∈ χ.target := ht ▸ mem_univ y
  have hs : ContDiff ℝ ∞ (w ∘ χ.symm) := contDiffOn_univ.mp (ht ▸
    contMDiffOn_iff_contDiffOn.mp (hw.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ)))
  rw [hm.classical_eq hs, ← Harmonic.laplace_chart hh hχ (χ.map_target hy) isOpen_univ
    (hw.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn (mem_univ _),
    χ.right_inv hy]

/-- The weak equation for the coordinate representative on a leaf with a global chart. -/
theorem leaf_tests (hh : IsRiemannian I h) (hχ : χ ∈ maximalAtlas I ∞ M)
    (ht : χ.target = univ) (hm : Metric (metricMatrix χ h)) (hw : ContMDiff I ℝ₀ ∞ w) :
    Weak (metricMatrix χ h) (w ∘ χ.symm) (Harmonic.laplacian hh w ∘ χ.symm) := by
  have hs : ContDiff ℝ ∞ (w ∘ χ.symm) := contDiffOn_univ.mp (ht ▸
    contMDiffOn_iff_contDiffOn.mp (hw.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ)))
  rw [show Harmonic.laplacian hh w ∘ χ.symm = classical (metricMatrix χ h) (w ∘ χ.symm) from
    funext (laplacian_chart hh hχ ht hm hw)]
  exact hm.classical_weak hs

end Leaf

/-- The complete statement for a chart metric on `ℝ³`. The function `f` is the trace of the
Levi-Civita Hessian in every orthonormal frame. -/
theorem laplace_tests (hg : Metric g) (hu : ContDiff ℝ ∞ u) :
    let f := Harmonic.laplacian hg.riemannian u
    (∀ x, ∀ e : Frame hg.riemannian x, f x = ∑ i, tensorBlock e.val
      (Tensor.hessian Initial.basis hg.riemannian.toSmoothMetric u x) i i) ∧
    (∀ x, f x = classical g u x) ∧ Weak g u f ∧
    ∀ v : Field ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      Integrable (fun x => ∑ a, ∑ b,
        q g x a b * classicalGradient u x a * classicalGradient v x b) ∧
      Integrable (fun x => ρ g x * f x * v x) ∧
      (∫ x, ∑ a, ∑ b, q g x a b * classicalGradient u x a * classicalGradient v x b) =
        -(∫ x, ρ g x * f x * v x) := by
  intro f
  have hw : ContMDiff I ℝ₀ ∞ u := contMDiff_iff_contDiff.mpr hu
  have hm : Metric (metricMatrix (OpenPartialHomeomorph.refl Point) (ambient g)) := by
    rwa [ambient_matrix]
  have hf : f = classical g u := by
    funext x
    have h := laplacian_chart hg.riemannian (chart_mem_maximalAtlas («I» := I) (n := ∞) (0 : Point))
      rfl hm hw x
    exact h.trans (congrArg (fun G => classical G u x) (ambient_matrix g))
  refine ⟨fun x e => Green.LogLapse.frame_hessian hg.riemannian hw e, congrFun hf, ?_⟩
  rw [hf]
  exact ⟨hg.classical_weak hu, fun v hv hc => hg.test_classical hu hv hc⟩

end Curvature.Elliptic.ScalarChart
