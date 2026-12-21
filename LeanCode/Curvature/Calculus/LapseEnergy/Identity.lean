import Curvature.Calculus.LapseEnergy.Graph

/-!
# Energy identity by dominated convergence

For `st:fd013-1:classical-lapse-energy` the L² differential has
already been obtained from uniform estimates. Its square now
dominates the tested energy density. The other side is dominated
by the original potential in L¹.
-/

open Filter MeasureTheory Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Green.LapseEnergy.Data

open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n V : M → ℝ} {S : ℝ} (H : Data hg n V)
include H

theorem limit_left (hs : SobolevBound hg S) :
    Tendsto (fun j => ∫ x, weight (scale j) (w n) x *
      hg.differentialNorm (w n) x ^ 2 ∂volumeMeasure hg) atTop
      (𝓝 (∫ x, hg.differentialNorm (w n) x ^ 2 ∂volumeMeasure hg)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (parts hg H.smooth_w H.levels (scale_pos j)).1.1)
    (H.norm_mem hs).integrable_sq ?_ ?_
  · intro j
    filter_upwards with x
    have hr := weight_range (scale j) (w n) x
    rw [Real.norm_of_nonneg (mul_nonneg hr.1 (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hr.2
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [H.derivative_limit x] with j hj
    have he : hg.differentialNorm (w n) x =
        weight (scale j) (w n) x * hg.differentialNorm (w n) x := by
      rw [← trunc_length hg (frame hg) H.smooth_w,← norm_d hg (frame hg),
        ← norm_d hg (frame hg)]
      exact congrArg norm hj.symm
    rw [sq,← mul_assoc,← he]

theorem limit_right :
    Tendsto (fun j => ∫ x, V x * n x * (H.seq j).val x ∂volumeMeasure hg) atTop
      (𝓝 (∫ x, V x * n x * w n x ∂volumeMeasure hg)) := by
  refine tendsto_integral_of_dominated_convergence V
    (fun j => (H.product (Hilbert.ManifoldEnergy.smooth (H.seq j)).continuous (H.test_unit (scale_pos j))).1)
    H.integrable (fun j => .of_forall (H.majorant (H.test_unit (scale_pos j)))) ?_
  exact .of_forall fun x => (H.value_limit x).const_mul _

theorem energy (hs : SobolevBound hg S) :
    (eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg)).toReal ^ 2 =
      ∫ x, V x * n x * w n x ∂volumeMeasure hg := by
  have he : hg.differentialNorm (w n) = hg.differentialNorm n := complement_length hg H.smooth
  rw [← he,← ENNReal.toReal_pow,LogLapse.norm_sq_eq (H.norm_mem hs),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))]
  exact tendsto_nhds_unique ((H.limit_left hs).congr (fun j => H.identity (scale_pos j)))
    H.limit_right

omit [T2Space M] in
theorem integral_le :
    (∫ x, V x * n x * w n x ∂volumeMeasure hg) ≤ (eLpNorm V 1 (volumeMeasure hg)).toReal := by
  rw [H.V_norm]
  exact integral_mono (H.product H.smooth_w.continuous H.range_w) H.integrable
    fun x => (Real.le_norm_self _).trans (H.majorant H.range_w x)

end Curvature.Green.LapseEnergy.Data
