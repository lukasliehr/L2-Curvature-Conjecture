import Curvature.ScalarRegion.Energy.Current.Regularity
import Curvature.Geometry.Bochner.Scalar

/-!
# An open representative for the wave operator

For `st:fm187-1:cut-energy` the local metric and scalar representatives
need only agree with the given data on the allowed side. On that side
the divergence of the gradient is the metric trace of the Hessian.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Chart

structure Representative (R : CutData) (p : ChartPoint) (f : ChartPoint → ℝ) where
  U : Set ChartPoint
  g : ChartPoint → Form ChartPoint
  T : ChartPoint → ChartPoint
  z : ChartPoint → ℝ
  mem : p ∈ R.O ∩ U
  metric : IsMetricOn g U
  smoothT : ContDiffOn ℝ ∞ T U
  smooth : ContDiffOn ℝ ∞ z U
  metric_eq : EqOn g R.g (R.O ∩ U)
  T_eq : EqOn T R.T (R.O ∩ U)
  z_eq : EqOn z f (R.O ∩ U)

variable {R : CutData} {p : ChartPoint} {f : ChartPoint → ℝ}

theorem representative (hp : p ∈ R.O) (hf : Germ R.O p f) :
    Nonempty (Representative R p f) := by
  obtain ⟨U,G,hu,hG,he⟩ := R.metric p hp
  obtain ⟨T,V,hv,hp',hT,ht⟩ := R.smoothT p hp
  obtain ⟨z,W,hw,hp'',hz,he'⟩ := hf
  exact ⟨⟨U ∩ (V ∩ W),G,T,z,⟨hp,hu,hp',hp''⟩,
    hG.mono (hG.isOpen.inter (hv.inter hw)) inter_subset_left,
    hT.mono (inter_subset_right.trans inter_subset_left),
    hz.mono (inter_subset_right.trans inter_subset_right),
    fun _ h => he ⟨h.1,h.2.1⟩,fun _ h => ht ⟨h.1,h.2.2.1⟩,
    fun _ h => he' ⟨h.1,h.2.2.2⟩⟩⟩

namespace Representative

variable (B : Representative R p f) (F : Frame R)

theorem dz_eq : EqOn (fderiv ℝ B.z) (fderivWithin ℝ f R.O) (R.O ∩ B.U) :=
  fun _ hq => (ChartSmooth.derivative_eq R.unique B.metric.isOpen B.smooth B.z_eq hq.1 hq.2).symm

theorem gradient_eq : EqOn (scalarGradient B.g B.z) (F.gradient f) (R.O ∩ B.U) := by
  intro q hq
  rw [scalarGradient,Frame.gradient,B.metric_eq hq,B.dz_eq hq]

theorem D_eq (v : ChartPoint) :
    R.covariant R.T p v = fderiv ℝ B.T p v + christoffel B.g p v (B.T p) := by
  rw [CutData.covariant_apply,Region.D,R.connection_eq B.mem.1 B.mem.2 B.metric B.metric_eq,
    ChartSmooth.derivative_eq R.unique B.metric.isOpen B.smoothT B.T_eq B.mem.1 B.mem.2,B.T_eq B.mem]

theorem gradient_derivative :
    R.covariant (F.gradient f) p = (B.g p).inverse.comp (scalarHessian B.g B.z p) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [CutData.covariant_apply,Region.D,R.connection_eq B.mem.1 B.mem.2 B.metric B.metric_eq,
    ChartSmooth.derivative_eq R.unique B.metric.isOpen (B.metric.smooth_scalarGradient B.smooth)
      (B.gradient_eq F) B.mem.1 B.mem.2,← B.gradient_eq F B.mem]
  exact B.metric.scalarGradient_deriv B.smooth B.mem.2 v

theorem source_eq : F.source f p = scalarLaplace B.g B.z p := by
  rw [Frame.source,CutData.div_trace,B.gradient_derivative]
  rfl

theorem source_trace (e : Basis Slot ℝ ChartPoint) :
    F.source f p = ∑ i, ∑ j, (gram (R.g p) e)⁻¹ i j * scalarHessian B.g B.z p (e i) (e j) := by
  rw [B.source_eq,scalarLaplace,B.metric.metricTrace_eq_sum B.mem.2 e,B.metric_eq B.mem]

end Representative
end Curvature.ScalarRegion
