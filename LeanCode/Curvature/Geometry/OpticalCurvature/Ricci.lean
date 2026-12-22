import Curvature.Geometry.RicciFrames
import Curvature.Geometry.OpticalCurvature.Trace

/-!
# Ricci as the trace of the mixed endomorphism

The centred chart identifies the tangent endomorphism with
the endomorphism used in the definition of the Ricci tensor.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.SmoothMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : BilinearField I M} (hg : SmoothMetric I g) {p : M}

def ricciEndomorphism (p : M) (v w : TangentSpace I p) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  let D := chartD I p p
  D.inverse.comp ((Chart.ricciEnd (hg.representative p) (extChartAt I p p) (D v) (D w)).comp D)

theorem ricciEndomorphism_apply (u v w : TangentSpace I p) :
    hg.ricciEndomorphism p v w u = hg.mixed p u v w := rfl

theorem ricciEndomorphism_pair (u v z w : TangentSpace I p) :
    g p (hg.ricciEndomorphism p v w u) z = hg.four p u v z w := by
  rw [hg.ricciEndomorphism_apply,hg.lower_mixed]

theorem ricciEndomorphism_trace (v w : TangentSpace I p) :
    LinearMap.trace ℝ _ (hg.ricciEndomorphism p v w).toLinearMap = hg.ricciValue p v w := by
  letI := tangent_finite I p
  have hd := chartD_invertible I (mem_extChartAt_source («I» := I) p)
  let B := Chart.ricciEnd (hg.representative p) (extChartAt I p p)
    (chartD I p p v) (chartD I p p w)
  let L := chartD I p p
  have he : (B.comp L).toLinearMap.comp L.inverse.toLinearMap = B.toLinearMap := by
    apply LinearMap.ext
    intro x
    change B (L (L.inverse x)) = B x
    exact congrArg B (hd.self_apply_inverse x)
  rw [hg.ricciValue_eq,Chart.ricci_apply]
  exact (LinearMap.trace_comp_comm' (B.comp L).toLinearMap L.inverse.toLinearMap).trans
    (congrArg (LinearMap.trace ℝ E) he)

end Curvature.SmoothMetric
