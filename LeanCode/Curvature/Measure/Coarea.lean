import Curvature.Measure.Coarea.Boundary
import Curvature.Measure.Coarea.Gradient
import Curvature.Measure.Coarea.Integrals
import Curvature.Geometry.MetricDefinitions.Slice
import Curvature.Tensor.Field

/-!
# Conventions for volume, coarea and null measures

Part 6, Definition 30.6 (`st:coarea:conventions`), items C1–C4.
Use `Tensor.RegularOn` on boundaryless open sets. In a model with a face,
use `Coarea.RegularTensor` to impose the local extension test on every
ambient component. Slice coordinates and induced metrics are
`SliceChart.homeomorph` and `SliceChart.induced`. The accompanying files
give the differential, integration and adjoint conventions.
-/

open Filter MeasureTheory Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Curvature.Coarea

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {p a a' : M} {r s : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The manifold hypotheses for C1, with the dimension inherited from
the model space. The open representatives are part of the convention. -/
def SmoothModel (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [MeasurableSpace M] [ChartedSpace H M] : Prop :=
  1 ≤ finrank ℝ E ∧ T2Space M ∧ SecondCountableTopology M ∧ BorelSpace M ∧
  IsManifold I ∞ M ∧ HasChartExtensions I I (id : M → M)

/-- The components of a real tensor at a valid coordinate point.
The vector slots use the chart differential, the covector slots
its inverse. -/
def tensorEntry (I : ModelWithCorners ℝ E H) (b : Basis ι ℝ E)
    (F : ∀ p : M, Tensor (TangentSpace I p) r s) (a : M)
    (i : Fin r → ι) (j : Fin s → ι) (y : E) : ℝ :=
  let p := (extChartAt I a).symm y
  Tensor.evaluate (fun t ↦ (b.dualBasis (i t)).comp (chartD I a p).toLinearMap)
    (fun t ↦ (chartD I a p).inverse (b (j t))) (F p)

/-- The finite-order and smooth extension requirement for mixed tensors
in coordinates that may meet the boundary. -/
def RegularTensor (I : ModelWithCorners ℝ E H) (b : Basis ι ℝ E) (k : ℕ∞ω)
    (F : ∀ p : M, Tensor (TangentSpace I p) r s) : Prop :=
  ∀ a y, y ∈ (extChartAt I a).target → ∀ i j,
    ExtendsAt k (extChartAt I a).target y (tensorEntry I b F a i j)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- The chart basis at a face is the full basis, including its transverse vector. -/
def coordinateBasis (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (hp : p ∈ (extChartAt I a).source) (b : Basis ι ℝ E) : Basis ι ℝ (TangentSpace I p) :=
  b.map (chartD_invertible I hp).choose.symm.toLinearEquiv

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
theorem coordinateBasis_apply (hp : p ∈ (extChartAt I a).source) (b : Basis ι ℝ E)
    (i : ι) : coordinateBasis I hp b i = (chartD I a p).inverse (b i) := by
  apply (chartD_invertible I hp).injective
  rw [(chartD_invertible I hp).self_apply_inverse, coordinateBasis, Basis.map_apply]
  have h := (chartD_invertible I hp).choose_spec
  exact (congrArg (fun L : TangentSpace I p →L[ℝ] E ↦
    L ((chartD_invertible I hp).choose.symm (b i))) h.symm).trans
      ((chartD_invertible I hp).choose.apply_symm_apply _)

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Fintype ι] in
theorem coordinateBasis_transition (hp : p ∈ (extChartAt I a).source) (b : Basis ι ℝ E)
    {f : E → E} {W : Set E} (P : ChartRepresentative I I id a a' p f W) (i : ι) :
    chartD I a' p (coordinateBasis I hp b i) =
      fderiv ℝ f (extChartAt I a p) (b i) := by
  have he := P.deriv hp P.mem (mdifferentiable_id p) (coordinateBasis I hp b i)
  rw [coordinateBasis_apply, (chartD_invertible I hp).self_apply_inverse] at he
  rw [coordinateBasis_apply]
  simpa only [mfderiv_id] using! he.symm

/-- Vector length for a Riemannian metric on any of the allowed models. -/
def vectorLength (g : BilinearField I M) {p : M} (X : TangentSpace I p) : ℝ :=
  Real.sqrt (g p X X)

end Curvature.Coarea
