import Curvature.Geometry.Temporal.Endpoints.Evolution
import Curvature.Geometry.TimeCut.Parametrization
import Curvature.Geometry.TimeCut.Leaf

/-!
# Labelled tensors under a time cut

For `st:main:development`, equality of the label metrics comes from
the differential of the cut inclusion. Their within-derivatives on
the smaller interval agree, so the metric evolution equation and
positive lapse identify both second forms, including on new faces.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.TimeCut.Structure
open Harmonic (X metricMatrix)
open Temporal (Leaf Parametrization ambient inLabels)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,X)

private theorem ext_matrix {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold S ∞ N]
    {f k : BilinearField S N}
    (h : ∀ χ ∈ maximalAtlas S ∞ N, ∀ y ∈ χ.target, ∀ i j,
      metricMatrix χ f y i j = metricMatrix χ k y i j) : f = k := by
  funext p
  let χ := chartAt X p
  have hχ : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas p
  have hp : p ∈ χ.source := mem_chart_source _ _
  have he : (f p).toBilinForm = (k p).toBilinForm := by
    apply LinearMap.BilinForm.ext_basis (Atlas.coordinateBasis hχ hp Initial.basis)
    intro i j
    have hh := h χ hχ _ (χ.map_source hp) i j
    rw [metricMatrix,metricMatrix,Matrix.of_apply,Matrix.of_apply,
      Atlas.coefficients_apply hχ hp,Atlas.coefficients_apply hχ hp] at hh
    simpa only [ContinuousLinearMap.toBilinForm_apply,Atlas.coordinateBasis_apply,
      Initial.basis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,Sobolev.axis] using hh
  ext u v
  exact congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace S p) => B u v) he

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N] {F : ℝ × N → M}
    (C : Structure I t K) (h : Temporal.Space I g J t) (P : Parametrization I g J t F)
    (hK : K.carrier ⊆ J.carrier)

include h

theorem label_metric (s : K) :
    letI := C.charts
    (C.parametrization h P hK).metric s.val = P.metric s.val := by
  letI := C.charts
  letI := C.manifold
  funext p
  ext u v
  rw [Parametrization.metric,Parametrization.metric,← P.restrict_ambient hK s.property,
    inducedField_apply,inducedField_apply,C.metric_apply,
    mfderiv_comp _ (C.smooth.mdifferentiable (by simp) _)
      ((C.slice_smooth P hK s.property).mdifferentiable (by simp) _)]
  rfl

omit [IsManifold S ∞ N] in
theorem label_lapse (s : K) (x : N) :
    letI := C.charts
    Curvature.lapse R (C.metric g) (t ∘ Subtype.val) (P.restrict hK (s.val,x)) =
      Curvature.lapse I g t (F (s.val,x)) := by
  letI := C.charts
  rw [C.lapse h.slab.metric h.slab.clock,P.restrict_val hK s.property]

variable [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem label_second (s : K) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    (C.parametrization h P hK).second (C.temporalSpace h hK) s.val = P.second h s.val := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let D := C.temporalSpace h hK
  let Q := C.parametrization h P hK
  apply ext_matrix
  intro χ hχ y hy i j
  let z : Temporal.Model := (s.val,y)
  have hz : z ∈ K.carrier ×ˢ χ.target := ⟨s.property,hy⟩
  have hz' : z ∈ J.carrier ×ˢ χ.target := ⟨hK s.property,hy⟩
  have hG (r : ℝ) (hr : r ∈ K.carrier) : Q.G χ (r,y) i j = P.G χ (r,y) i j :=
    congrArg (fun B => metricMatrix χ B y i j) (C.label_metric h P hK ⟨r,hr⟩)
  have hp := ((P.metric_time h hχ hz' i j).mono hK).congr
    (f₁ := fun r => Q.G χ (r,y) i j) hG (hG _ s.property)
  have hq := Q.metric_time D hχ hz i j
  have he := (K.uniqueDiff s.val s.property).eq_deriv _ hq hp
  have hn : Q.n χ z = P.n χ z := C.label_lapse h P hK s (χ.symm y)
  rw [hn] at he
  have hl : 0 < P.n χ z := h.slab.lapse_pos _
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hl.ne') he

end Curvature.TimeCut.Structure
