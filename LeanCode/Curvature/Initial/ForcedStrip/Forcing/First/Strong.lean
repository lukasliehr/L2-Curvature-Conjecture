import Curvature.Initial.ForcedStrip.FirstTheta.Bounds
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Source
import Curvature.Initial.ForcedStrip.FirstThresholds

/-!
# Strong scalar terms of the first forcing

For `st:initial-angular:r-forcing`, transfer strip estimates to
area and then to order zero in the horizontal Fourier scale. Both
steps use the original graph and the same smallness threshold.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.First
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times frame length dV)
open Norms (timeMeasure timeLp leafH mixedH leafLp stripLp mixedLp)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Elliptic (leaf_length)
open LapseMultipliers (split)
set_option maxHeartbeats 480000

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {u z : Ambient → ℝ} {A : ℝ≥0∞}

theorem compare (hu : Estimate F g w 2 u A)
    (he : ∀ x ∈ F.S w, |z x| ≤ u x) : stripLp F g w 2 z ≤ A := by
  refine le_trans (eLpNorm_mono_ae ?_) hu.bound
  filter_upwards [ae_restrict_mem (μ := dV g) (Volume.closed w F).measurableSet] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (he x hx).trans (le_abs_self _)

include H

theorem mixed_two (hs : CL*ε ≤ 1/2) (hu : Estimate F g w 2 u A) :
    mixedLp F g w 2 2 u ≤ 2 * A := by
  have hh := (Volume.comparison H w hs hu.measurable).2
  exact hh.trans (mul_le_mul' ((ENNReal.ofReal_le_ofReal
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : √2 ≤ 2)).trans_eq (by norm_num)) hu.bound)

theorem mixed_zero (hs : CL*ε ≤ 1/2) (hu : Estimate F g w 2 u A) :
    mixedH F w 2 0 u ≤ 4 * A := by
  have hm : AEMeasurable (fun s => leafH F w s 0 u) timeMeasure :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (Measurable.scalar hu.continuous 0).measurable
  have hn := (Volume.comparison H w hs hu.measurable).1
  have hc : Norms.factor CL ε ≤ 2 := by
    have hc' : Norms.c CL ε ≤ 4 := by
      unfold Norms.c EntireGraph.M
      have ha := mul_nonneg (zero_le_one.trans H.ambient.constant) H.ambient.positive.le
      nlinarith
    rw [Norms.factor,ENNReal.ofReal_rpow_of_pos (Norms.c_pos _ _),
      show (1/2:ℝ≥0∞).toReal = (1/2:ℝ) by norm_num,← Real.sqrt_eq_rpow,
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hc'⟩)
  refine le_trans (Norms.time_le 2 (Norms.factor CL ε) hm hn ?_)
    ((mul_le_mul' hc (mixed_two H hs hu)).trans_eq (by ring))
  intro s ht
  exact (Norms.scalar H.ambient ht (H.low.slope_bound w s ht)
    (hu.continuous.comp_continuous (F.chart w ht).1.continuous
      (fun _ => F.mem w ⟨ht,trivial⟩))).1

variable (hu : Regular (F.S w) u)
include hu

theorem laplace_eq {x : Ambient} (hx : x ∈ F.S w) :
    F.laplaceP g w u x = ∑ i, F.hessianP g w u x (F.leafFrame g w x i) (F.leafFrame g w x i) := by
  have ht := split H hx (F.thetaForm g w x)
  simp only [Phase.thetaForm_apply,(F.theta_normal H.ambient.data.positive w H.inverse hx _).1,
    add_zero] at ht
  rw [H.laplaceP_eq hx hu,Phase.laplace,VectorTrace.metricTrace_frame H,split H hx,
    add_sub_cancel_right,Phase.H,ht,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    sub_eq_of_eq_add (H.hessian_tangent hx hu
      (F.frame_du w g H.inverse hx i) (F.frame_du w g H.inverse hx i))

theorem laplace_continuous : ContinuousOn (F.laplaceP g w u) (F.S w) := by
  have he (i) := (VectorTrace.smooth_leafFrame H w i).continuousOn
  have hp (i) := FirstTheta.projection_continuous H (he i)
  have hg := ((H.ambient.joint_form F).restrict w).smooth.continuousOn
  have hd (i) := FirstTheta.projection_continuous H
    (LapseMultipliers.along_continuous H (VectorTrace.regular_dP H hu) (hp i))
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    (hg.clm_apply (hd i)).clm_apply (he i)).congr ?_
  intro x hx
  rw [laplace_eq H hu hx]
  exact Finset.sum_congr rfl fun i _ => FirstTheta.Bounds.hessian_projected H hu hx _ _

theorem laplace_two (hh : Estimate F g w 2 (F.hessianLength g w u) A) :
    Estimate F g w 2 (F.laplaceP g w u) (2 * A) := by
  refine ⟨laplace_continuous H hu,?_⟩
  have he := hh.scale 2
  norm_num only [Nat.cast_ofNat] at he
  refine compare he fun x hx => ?_
  rw [laplace_eq H hu hx]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hi (i) := FirstTheta.hessianP_le H hu hx (F.leafFrame g w x i) (F.leafFrame g w x i)
  simp only [leaf_length H hx,mul_one] at hi
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp)

end Curvature.Initial.ForcedStrip.Forcing.First
