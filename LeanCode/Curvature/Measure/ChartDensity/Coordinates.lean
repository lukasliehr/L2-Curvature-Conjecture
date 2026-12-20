import Curvature.Geometry.Ambient
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The differential of a chart parametrization

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`) and Part 6, Proposition 30.9
(`sc:coarea:volume`). Charts go from Euclidean parameters to points of the
manifold. Derivatives within the parameter domain retain all ambient slots
at a boundary. Bijectivity of each differential follows from the C¹ chart
identities and equality of dimensions.
-/

open Filter Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A C¹ coordinate system, including the inverse of an extended chart
in the half-space model. The two maps need regularity only where defined. -/
structure MetricCoordinates (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] extends PartialEquiv E M where
  source_borel : @MeasurableSet E (borel E) source
  source_unique : UniqueDiffOn ℝ source
  target_open : IsOpen target
  parametrization : ContMDiffOn 𝓘(ℝ, E) I 1 toFun source
  coordinates : ContMDiffOn I 𝓘(ℝ, E) 1 invFun target

namespace MetricCoordinates

/-- All manifold charts, including the two time faces, are admissible. -/
def preferred (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (a : M) :
    MetricCoordinates I M where
  toPartialEquiv := (extChartAt I a).symm
  source_borel := by
    letI := borel E
    letI : BorelSpace E := ⟨rfl⟩
    change MeasurableSet (extChartAt I a).target
    rw [extChartAt_target]
    exact ((chartAt H a).open_target.preimage I.continuous_symm).measurableSet.inter
      I.isClosed_range.measurableSet
  source_unique := uniqueDiffOn_extChartAt_target a
  target_open := isOpen_extChartAt_source a
  parametrization := contMDiffOn_extChartAt_symm a
  coordinates := by
    change ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I a) (extChartAt I a).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt

/-- Additional C¹ diffeomorphisms between open sets are admissible. -/
def ofOpen (X : OpenPartialHomeomorph E M)
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 X X.source)
    (hi : ContMDiffOn I 𝓘(ℝ, E) 1 X.symm X.target) : MetricCoordinates I M where
  toPartialEquiv := X.toPartialEquiv
  source_borel := by
    letI := borel E
    letI : BorelSpace E := ⟨rfl⟩
    exact X.open_source.measurableSet
  source_unique := X.open_source.uniqueDiffOn
  target_open := X.open_target
  parametrization := hf
  coordinates := hi

variable (X Y : MetricCoordinates I M) {y : E} {p : M}

theorem source_measurable [MeasurableSpace E] [BorelSpace E] : MeasurableSet X.source := by
  borelize E
  exact X.source_borel

/-- The basis vectors of the chart are the images under this map. -/
def paramD (y : E) : E →L[ℝ] TangentSpace I (X.toFun y) :=
  mfderivWithin 𝓘(ℝ, E) I X.toFun X.source y

def coordD (p : M) : TangentSpace I p →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) X.invFun p

def transitionD (y : E) : E →L[ℝ] E := (Y.coordD (X.toFun y)).comp (X.paramD y)

theorem transition_deriv (hy : y ∈ X.source) (hp : X.toFun y ∈ Y.target) :
    HasFDerivWithinAt (Y.invFun ∘ X.toFun) (X.transitionD Y y) X.source y := by
  have hc := (Y.coordinates.contMDiffAt (Y.target_open.mem_nhds hp)).mdifferentiableAt one_ne_zero
  have hf := (X.parametrization y hy).mdifferentiableWithinAt one_ne_zero
  have he := mfderiv_comp_mfderivWithin y hc hf (X.source_unique y hy).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  have hd := mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (hc.comp_mdifferentiableWithinAt y hf)
  have h : fderivWithin ℝ (Y.invFun ∘ X.toFun) X.source y = X.transitionD Y y := he
  rw [← h]
  exact hd.hasFDerivWithinAt

theorem coordD_paramD (hy : y ∈ X.source) (u : E) :
    X.coordD (X.toFun y) (X.paramD y u) = u := by
  have h := (X.transition_deriv X hy (X.map_source' hy)).fderivWithin (X.source_unique y hy)
  have he : EqOn (X.invFun ∘ X.toFun) id X.source := fun _ hz ↦ X.left_inv' hz
  rw [fderivWithin_congr he (he hy), fderivWithin_id (X.source_unique y hy)] at h
  exact DFunLike.congr_fun h.symm u

theorem paramD_injective (hy : y ∈ X.source) : Function.Injective (X.paramD y) :=
  Function.LeftInverse.injective (X.coordD_paramD hy)

variable [FiniteDimensional ℝ E]

theorem paramD_surjective (hy : y ∈ X.source) : Function.Surjective (X.paramD y) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (X.paramD y).toLinearMap) rfl).mp
  exact X.paramD_injective hy

theorem paramD_coordD (hy : y ∈ X.source) (u : TangentSpace I (X.toFun y)) :
    X.paramD y (X.coordD (X.toFun y) u) = u := by
  obtain ⟨v, rfl⟩ := X.paramD_surjective hy u
  rw [X.coordD_paramD hy]

theorem paramD_invertible (hy : y ∈ X.source) : (X.paramD y).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := X.coordD (X.toFun y))
  · exact ContinuousLinearMap.ext (X.paramD_coordD hy)
  · exact ContinuousLinearMap.ext (X.coordD_paramD hy)

/-- Full Gram form of the geometric tensor in the parameter coordinates. -/
def form (g : BilinearField I M) (y : E) : Chart.Form E :=
  pullForm (X.paramD y) (g (X.toFun y))

theorem form_apply (g : BilinearField I M) (y u v : E) :
    X.form g y u v = g (X.toFun y) (X.paramD y u) (X.paramD y v) := rfl

theorem form_coordD (g : BilinearField I M) (hp : p ∈ X.target) (u v : TangentSpace I p) :
    X.form g (X.invFun p) (X.coordD p u) (X.coordD p v) = g p u v := by
  obtain ⟨z, hz, rfl⟩ := X.toPartialEquiv.surjOn hp
  rw [X.left_inv' hz, X.form_apply, X.paramD_coordD hz, X.paramD_coordD hz]

theorem form_transition (g : BilinearField I M) (hp : X.toFun y ∈ Y.target) (u v : E) :
    X.form g y u v =
      Y.form g (Y.invFun (X.toFun y)) (X.transitionD Y y u) (X.transitionD Y y v) :=
  (Y.form_coordD g hp (X.paramD y u) (X.paramD y v)).symm

theorem form_invertible {g : BilinearField I M} (hg : SmoothMetric I g)
    (hy : y ∈ X.source) : (X.form g y).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v h
  apply X.paramD_injective hy
  apply hg.nondegenerate
  ext w
  obtain ⟨z, rfl⟩ := X.paramD_surjective hy w
  exact DFunLike.congr_fun h z

theorem preferred_form (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (g : BilinearField I M) (a : M) (hy : y ∈ (extChartAt I a).target) :
    (preferred I a).form g y = chartMetric I g a y := by
  let X := preferred I a
  have hd : (X.paramD y) = (chartD I a (X.toFun y)).inverse := by
    ext v
    exact ((chartD_invertible I ((extChartAt I a).map_target hy)).inverse_apply_eq.mpr
      (X.coordD_paramD hy v).symm).symm
  change X.form g y = _
  rw [form, hd]
  rfl

end MetricCoordinates

end Curvature
