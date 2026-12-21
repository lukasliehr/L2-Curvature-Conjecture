import Curvature.Geometry.Temporal.Fields
import Curvature.Geometry.Temporal.Orientation

/-!
# The spatial frame in ambient coordinates

For `st:fd010-1:normal-regularity`, the spatial differential of the
actual chart representation of the parametrization identifies label
vectors with the kernel of the clock. This includes the attained faces.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

abbrev labelD (I : ModelWithCorners ℝ E H) (F : ℝ × N → M)
    (χ : OpenPartialHomeomorph N X) (a : M) (z : Model) : X →L[ℝ] E :=
  fderiv ℝ (fun y => extChartAt I a (inLabels F χ (z.1,y))) z.2

namespace Parametrization

variable (P : Parametrization I g J t F) [IsManifold I ∞ M]
    {χ : OpenPartialHomeomorph N X} {a : M} {z : Model}

include P

theorem label_deriv (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ region I J F χ a) (v : X) :
    fderiv ℝ (fun y => extChartAt I a (inLabels F χ (z.1,y))) z.2 v =
      chartD I a (inLabels F χ z) (mfderiv S I (ambient F z.1) (χ.symm z.2)
        (mfderiv S S χ.symm z.2 v)) := by
  have hc := (contMDiffAt_symm_of_mem_maximalAtlas hχ hz.1.2).mdifferentiableAt (by simp)
  have hf := (P.smooth z.1 hz.1.1).mdifferentiable (by simp) (χ.symm z.2)
  have he : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) ((ambient F z.1 ∘ χ.symm) z.2) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact hz.2)
  have hD := mfderiv_comp _ he (hf.comp _ hc)
  rw [mfderiv_eq_fderiv,mfderiv_comp _ hf hc] at hD
  exact DFunLike.congr_fun hD v

variable [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    (h : Space I g J t)

omit [∀ s : J, ChartedSpace X (Leaf J t s)] in
theorem label_metric (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ region I J F χ a)
    (v w : X) :
    chartMetric I g a (extChartAt I a (inLabels F χ z))
        (labelD I F χ a z v) (labelD I F χ a z w) =
      Atlas.coefficients χ (P.metric z.1) z.2 v w := by
  rw [labelD, P.label_deriv hχ hz, P.label_deriv hχ hz,chartMetric_map I g hz.2]
  rfl

include h

theorem label_orthogonal (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ region I J F χ a)
    (v : X) :
    chartMetric I g a (extChartAt I a (inLabels F χ z))
      (chartD I a (inLabels F χ z) (normal I g t (inLabels F χ z)))
      (labelD I F χ a z v) = 0 := by
  rw [labelD,P.label_deriv hχ hz,chartMetric_map I g hz.2]
  apply h.slab.metric.toSmoothMetric.normal_orthogonal
  let s : J := ⟨z.1,hz.1.1⟩
  rw [show z.1 = s.val from rfl, P.tangent h s]
  exact h.slab.dt_slice s (P.map s (χ.symm z.2))
    (mfderiv S S (P.map s) (χ.symm z.2) (mfderiv S S χ.symm z.2 v))

variable [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem label_metric_invertible (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target) :
    (Atlas.coefficients χ (P.metric z.1) z.2).IsInvertible :=
  ((P.riemannian h ⟨z.1,hz.1⟩).toSmoothMetric.chart_metric hχ).invertible _ hz.2

theorem label_metric_positive (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target)
    (u : X) (hu : u ≠ 0) : 0 < Atlas.coefficients χ (P.metric z.1) z.2 u u := by
  obtain ⟨x,hx,he⟩ := χ.surjOn hz.2
  rw [← he,Atlas.coefficients_apply hχ hx]
  exact P.positive h ⟨z.1,hz.1⟩ x _ ((map_ne_zero_iff _ (Atlas.differential hχ hx).symm.injective).mpr hu)

theorem label_surj (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ region I J F χ a)
    (w : TangentSpace I (inLabels F χ z)) (hw : mvfderiv I t (inLabels F χ z) w = 0) :
    ∃ v, labelD I F χ a z v = chartD I a (inLabels F χ z) w := by
  let s : J := ⟨z.1,hz.1.1⟩
  let x := χ.symm z.2
  have hker : w ∈ LinearMap.ker (mvfderiv I t (inclusion J t s (P.map s x))).toLinearMap := hw
  rw [← h.slab.tangent_eq_ker s (P.map s x)] at hker
  obtain ⟨u,hu⟩ := hker
  obtain ⟨v,hv⟩ := (P.derivative_bijective h s x).2 u
  have hc : Function.Surjective (mfderiv S S χ.symm z.2) := by
    obtain ⟨y,hy,he⟩ := χ.surjOn hz.1.2
    rw [← he]
    exact (Atlas.differential hχ hy).symm.surjective
  obtain ⟨r,hr⟩ := hc v
  refine ⟨r,?_⟩
  rw [labelD,P.label_deriv hχ hz,hr]
  apply congrArg (chartD I a (inLabels F χ z))
  change mfderiv S I (ambient F s) x v = w
  exact (DFunLike.congr_fun (P.tangent h s x) v).trans
    ((congrArg (mfderiv S I (inclusion J t s) (P.map s x)) hv).trans hu)

end Parametrization
end Curvature.Temporal
