import Curvature.Parabolic.SmoothGraph.Time
import Curvature.Parabolic.EnergySpace

/-!
# Replacing the energy velocity by a continuous integrand

For `sc:parabolic:geometric-reduction` the velocity agrees almost
everywhere with the right hand side on the open time interval.
Pass to the closed-interval primitive by restricting this equality
to each initial segment, including the empty segment.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Primitive
open Sobolev (Domain)
open SmoothGraph (Args Input arguments)
open Energy (μ Times Square)
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : Set E} {T : ℝ} {hT : 0 < T} {U : Input E T} {f : Args E → H 4}

theorem of_ae {V : E × Domain 2 → Square T (H 4)}
    (hi : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t : Times T,
      U p t = U p (Energy.start hT) + Energy.primitive (V p) t)
    (he : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ᵐ r ∂μ T, ∀ hr : r ∈ Icc 0 T,
      V p r = f (arguments U p ⟨r,hr⟩)) :
    SmoothGraph.Primitive hT Λ U f := by
  intro p hp t
  rw [hi p hp t,Energy.primitive,intervalIntegral.integral_of_le t.property.1,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine congrArg (U p (Energy.start hT) + ·) (integral_congr_ae ?_)
  refine Eventually.filter_mono (ae_mono (Energy.measure_le t)) ?_
  have hμ : ∀ᵐ r ∂μ T, r ∈ Ioo (0:ℝ) T := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hμ,he p hp] with r hr h
  let s : Times T := ⟨r,Ioo_subset_Icc_self hr⟩
  exact (h s.property).trans (congrArg f (CurveIntegral.extend_coe hT.le (arguments U p) s).symm)

end Curvature.Parabolic.Graph.Primitive
