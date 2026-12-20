import Curvature.Measure.Divergence.Integral
import Curvature.Measure.Divergence.Weight

/-!
# Divergence of a C¹ vector field

Part 2, Lemma 10.54 (`st:geometry:divergence-lemma`). Trace the actual
covariant derivative on each tangent fibre. Conjugation by a chart
differential gives the coordinate formula in every smooth chart.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Topology Manifold

noncomputable section

namespace Curvature

open Chart Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {g : BilinearField 𝓘(ℝ, E) M}
    {V : ∀ p : M, TangentSpace 𝓘(ℝ, E) p} {φ : M → ℝ} {p : M}
local notation "I" => 𝓘(ℝ, E)

/-- The closed support of a section of the tangent bundle. -/
def vectorSupport (V : ∀ p : M, TangentSpace I p) : Set M := closure {p | V p ≠ 0}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem vector_zero_near (hp : p ∉ vectorSupport V) : ∀ᶠ z in 𝓝 p, V z = 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hp] with z hz
  exact by_contra fun h ↦ hz (subset_closure h)

set_option backward.isDefEq.respectTransparency false in
theorem Atlas.vectorCoords_C1 (hχ : χ ∈ maximalAtlas I ∞ M)
    (hV : ContMDiff I (I).tangent 1 (T% V)) :
    ContDiffOn ℝ 1 (vectorCoords χ V) χ.target := by
  letI := FiniteDimensional.complete ℝ E
  apply χ.open_target.contDiffOn_iff.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := χ.surjOn hy
  have hi := contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)
  have hinv : (mfderiv I I χ.symm (χ x)).IsInvertible := ⟨(differential hχ hx).symm, rfl⟩
  have hc := (hV (χ.symm (χ x))).mpullback_vectorField_preimage hi hinv
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact contMDiffAt_iff_contDiffAt.mp
    ((contMDiff_snd_tangentBundle_modelSpace E I).contMDiffAt.comp _ hc)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem Atlas.scalar_C1 (hχ : χ ∈ maximalAtlas I ∞ M) (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ) :
    ContDiffOn ℝ 1 (φ ∘ χ.symm) χ.target :=
  contMDiffOn_iff_contDiffOn.mp (hφ.comp_contMDiffOn
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le (by simp)))

namespace SmoothMetric

/-- Divergence as the real trace on the full tangent space. -/
def divergence (hg : SmoothMetric I g) (V : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  LinearMap.trace ℝ _ (hg.vectorDerivative V p).toLinearMap

theorem divergence_inChart (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hV : MDifferentiableAt I (I).tangent (T% V) p) :
    hg.divergence V p = traceL (fderiv ℝ (vectorCoords χ V) (χ p) +
      christoffel (coefficients χ g) (χ p) (vectorCoords χ V (χ p))) := by
  let e := differential hχ hp
  let A := fderiv ℝ (vectorCoords χ V) (χ p) +
    christoffel (coefficients χ g) (χ p) (vectorCoords χ V (χ p))
  have he : e.toLinearEquiv.conj (hg.vectorDerivative V p).toLinearMap = A.toLinearMap := by
    apply LinearMap.ext
    intro w
    change e (hg.vectorDerivative V p (e.symm w)) = A w
    have H := hg.vectorDerivative_inChart hχ hp hV (e.symm w)
    rw [← vectorCoords_apply hχ hp V,
      show differential hχ hp (e.symm w) = w from e.apply_symm_apply w,
      (hg.chart_metric hχ).christoffel_symm (χ.map_source hp)] at H
    exact H
  exact (LinearMap.trace_conj' (hg.vectorDerivative V p).toLinearMap e.toLinearEquiv).symm.trans
    (congrArg (LinearMap.trace ℝ E) he)

/-- Reciprocal-density form of the coordinate divergence identity. -/
theorem divergence_formula (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hV : MDifferentiableAt I (I).tangent (T% V) p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) :
    hg.divergence V p = (metricDensity b (coefficients χ g (χ p)))⁻¹ *
      traceL (fderiv ℝ (fun y ↦ metricDensity b (coefficients χ g y) • vectorCoords χ V y)
        (χ p)) := by
  have hG := hg.chart_metric hχ
  rw [hg.divergence_inChart hχ hp hV, ← hG.divergence_density (χ.map_source hp) b
    (differentiableAt_vectorCoords hχ hp hV), mul_comm _ (metricDensity _ _)]
  exact (inv_mul_cancel_left₀ (metricDensity_pos b
    (hG.invertible _ (χ.map_source hp))).ne' _).symm

theorem divergence_continuous (hg : SmoothMetric I g)
    (hV : ContMDiff I (I).tangent 1 (T% V)) : Continuous (hg.divergence V) := by
  letI := FiniteDimensional.complete ℝ E
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := chartAt E x
  have he := chart_mem_maximalAtlas («I» := I) (n := ∞) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hv := vectorCoords_C1 he hV
  have hD := traceL.continuous.comp_continuousOn
    ((hv.continuousOn_fderiv_of_isOpen e.open_target le_rfl).add
      ((hg.chart_metric he).smooth_christoffel.continuousOn.clm_apply hv.continuousOn))
  refine ((hD.continuousAt (e.open_target.mem_nhds (e.map_source hx))).comp
    (e.continuousAt hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.eventually_mem hx] with z hz
  exact hg.divergence_inChart he hz ((hV z).mdifferentiableAt one_ne_zero)

theorem divergence_eq_zero (hg : SmoothMetric I g)
    (hV : ContMDiff I (I).tangent 1 (T% V)) (hp : p ∉ vectorSupport V) :
    hg.divergence V p = 0 := by
  let e := chartAt E p
  have he := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hx : p ∈ e.source := mem_chart_source _ _
  have hz : vectorCoords e V =ᶠ[𝓝 (e p)] 0 := by
    have h := vector_zero_near hp
    rw [← e.left_inv hx] at h
    filter_upwards [(e.continuousAt_symm (e.map_source hx)).eventually h] with z hv
    simp [vectorCoords, VectorField.mpullback_apply, hv]
    rfl
  rw [hg.divergence_inChart he hx ((hV p).mdifferentiableAt one_ne_zero),
    hz.fderiv_eq, hz.eq_of_nhds]
  simp

end SmoothMetric

theorem vector_action_continuous (hV : ContMDiff I (I).tangent 1 (T% V))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ) :
    Continuous (fun p ↦ mvfderiv I φ p (V p)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := chartAt E x
  have he := chart_mem_maximalAtlas («I» := I) (n := ∞) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hv := vectorCoords_C1 he hV
  have hD := ((scalar_C1 he hφ).continuousOn_fderiv_of_isOpen e.open_target le_rfl).clm_apply
    hv.continuousOn
  refine ((hD.continuousAt (e.open_target.mem_nhds (e.map_source hx))).comp
    (e.continuousAt hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.eventually_mem hx] with z hz
  exact (vectorCoords_action he hz ((hφ z).mdifferentiableAt one_ne_zero) V).symm

end Curvature
