import Curvature.Extension.Classical.Final.Source.Local
import Curvature.Extension.Classical.Boundary.Weak.Source

/-!
# Pointwise identification on the exterior

The continuous inverse and the smooth projected tensor give the
classical nonlinear expression there. Positivity on the whole space
follows directly from smallness of the correction, independently
of the value of the seed.
-/

open Filter MeasureTheory Metric Set
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff Topology Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical.Final

open Weighted Residual Interior

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

variable {z : Correction} {d : Data} {c : Choices} {f : X → SourceValue}
    {v : X → CorrectionValue}

theorem metricValue_positive (hz : z ∈ ball (0 : Correction) τ) (hv : ContDiff ℝ ∞ v)
    (he : Represents z v) : Positive (metricValue v) univ := by
  rw [← local_metric_eq hv he]
  exact (weak_data (correction_mem hz)).positive

theorem nonlinear_smooth (hv : ContDiff ℝ ∞ v) (hp : Positive (metricValue v) univ) :
    ContDiff ℝ ∞ (nonlinear v) := by
  have ha := first_smooth hv
  have hb := second_smooth hv
  have hg : ContDiff ℝ ∞ (metricValue v) :=
    contDiff_const.add (matrix_smooth ha)
  have hk := local_project_smooth hg (matrix_smooth hb) hp
  have hh := Boundary.constraint_smooth (Ω := ⊤) hg.contDiffOn hk hp
  exact (Boundary.localLinear_smooth ha hb).sub (contDiffOn_univ.mp hh)

theorem source_exterior_eq (hy : pair z (d.seedClass c) ∈ ball (0 : Input) τ)
    (hr : RepresentsY (F (pair z (d.seedClass c))) f) (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) (he : Represents z v) :
    EqOn f (nonlinear v) (exterior (5/4) : Set X) := by
  have hz := correction_small hy
  have hz' := hz
  rw [mem_ball, dist_zero_right] at hz'
  have hn := local_N hz' hv he
  have hn' : NRaw z =ᵐ[volume] nonlinear v :=
    (field_ae (represents_N hz)).symm.trans (field_ae hn)
  have hh := (source_exterior hy hr).trans (ae_restrict_of_ae hn')
  exact Measure.eqOn_of_ae_eq hh hf.continuous.continuousOn
    (nonlinear_smooth hv (metricValue_positive hz hv he)).continuous.continuousOn
    (by rw [(exterior (5/4)).isOpen.interior_eq]; exact subset_closure)

end Curvature.Extension.Classical.Final
