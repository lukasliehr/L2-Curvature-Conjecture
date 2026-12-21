import Curvature.Geometry.Bochner.Scalar
import Curvature.Geometry.Clock
import Curvature.Measure.Coarea

/-!
# Symmetric Hessian at either face

For st:coarea:connection-identities, use an open representative of the
scalar and metric in the same chart. Their gradient represents the actual
gradient on the whole allowed side. Its connection derivative at a face
acts on unrestricted ambient vectors.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open Chart

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I 1 M] {g : BilinearField I M}
    {f : M → ℝ} {a p : M} {G : E → Form E} {u : E → ℝ} {U V : Set E}

theorem gradient_representative (hg : SmoothMetric I g)
    (A : MetricRepresentative I g a p G U) (C : ScalarRepresentative I f a p u V) :
    VectorRepresentative I (gradient I g f) a p (scalarGradient G u) (U ∩ V) := by
  letI := FiniteDimensional.complete ℝ E
  let B := A.restrict C.isOpen C.mem
  refine ⟨B.metric.isOpen, B.mem,
    B.metric.smooth_scalarGradient (C.smooth.mono inter_subset_right), ?_⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := (extChartAt I a).surjOn hz.1
  rw [vectorEntry_apply hq,gradient,C.deriv hq hz.2.2]
  exact (hg.inverse_map (show MetricRepresentative I g a q G U from
    ⟨hq,hz.2.1,A.metric,A.agrees⟩) _).symm

theorem smooth_gradient (hg : SmoothMetric I g) (hf : SmoothScalar I f) :
    SmoothField I (gradient I g f) := by
  intro p a ha
  obtain ⟨_,_,A⟩ := hg.local_extension p a ha
  obtain ⟨_,_,C⟩ := hf p a ha
  exact ⟨_,_,gradient_representative hg A C⟩

theorem symmetric_gradient (hg : SmoothMetric I g) (hf : SmoothScalar I f)
    (p : M) (Y Z : TangentSpace I p) :
    g p (hg.vectorDerivative (gradient I g f) p Y) Z =
    g p (hg.vectorDerivative (gradient I g f) p Z) Y := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨U,A⟩ := hg.representative_spec p
  obtain ⟨u,V,C⟩ := hf p p A.source
  have B := A.restrict C.isOpen C.mem
  have hu := C.smooth.mono (show U ∩ V ⊆ V from inter_subset_right)
  have D := gradient_representative hg A C
  let G := hg.representative p
  let x := extChartAt I p p
  have he (v w : TangentSpace I p) :
      g p (hg.vectorDerivative (gradient I g f) p v) w =
        scalarHessian G u x (chartD I p p v) (chartD I p p w) := by
    rw [← A.eval A.source A.mem, SmoothMetric.vectorDerivative,
      D.vectorDerivativeInChart_apply A.source, (chartD_invertible I A.source).self_apply_inverse,
      B.metric.scalarGradient_deriv hu B.mem, (B.metric.invertible _ B.mem).self_apply_inverse]
  rw [he, he]
  exact B.metric.scalarHessian_symm hu B.mem _ _

end Curvature.Coarea
