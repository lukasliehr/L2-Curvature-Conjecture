import Curvature.Extension.Classical.Boundary.Assembly.Fields
import Curvature.Extension.Classical.Final.Source.Exterior
import Curvature.Extension.Classical.Final.Dyadic.Scaling

/-!
# Matching the two rescaled fields on a neighbourhood of the shell

The raw correction and joined fields differ by the seed in the metric
slot and by the metric trace projection in the second slot. On the open
exterior, the seed vanishes. We upgrade the a.e. identity for the joined
tensor there before transferring any Hölder norm.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical.Final
open Weighted Boundary Interior Residual
open scoped Radial.RightInverse

variable {c : Choices} {d : Data} {s : Low.Param → Correction}
    {R : ℝ} (w : Fields c d s)

theorem field_phi : Phi w.y = 0 := by
  have hp : RepresentsY (Phi w.y) (PhiRaw w.z (d.seedClass c)) := represents_Phi w.in_ball
  refine hp.unique ?_
  have h₁ := (w.constraints.fun_comp WithLp.fst).symm
  have h₂ := (w.constraints.fun_comp WithLp.snd).symm
  exact ⟨(on_volume (Space.repr_zero (L := orderedLayout 0) (E := ℝ) (ν := -5/2))).trans h₁,
    (on_volume (Space.repr_zero (L := orderedLayout 0) (E := X) (ν := -5/2))).trans h₂⟩

theorem first_exterior :
    EqOn (fun x => w.g x - eSym) (Interior.first w.v) (exterior (5/4) : Set X) := by
  intro x hx
  have h : matrixField w.g x = metricValue w.v x :=
    (seed_metric_outside d c w.z hx).trans (congrFun (local_metric_eq w.v_smooth w.v_rep) x)
  apply Subtype.ext
  apply entries.injective
  change entries ((w.g x).val - e) = _
  rw [map_sub, entries_e]
  change matrixField w.g x - Radial.euclideanMetric = matrixField (Interior.first w.v) x
  rw [h, metricValue, add_sub_cancel_left]

theorem projected_exterior :
    EqOn (fun x => (w.k x).val) (projected w.v) (exterior (5/4) : Set X) := by
  have hp := metricValue_positive (correction_small w.in_ball) w.v_smooth w.v_rep
  have hg : ContDiff ℝ ∞ (metricValue w.v) := contDiff_const.add (matrix_smooth w.v_upper)
  have hc := (contDiffOn_univ.mp (local_project_smooth hg (matrix_smooth w.v_lower) hp)).continuous
  have he₀ : matrixField w.k =ᵐ[vol (exterior (5/4))] joinedK w.z (d.seedClass c) :=
    ae_restrict_of_ae w.k_ae
  have he₁ : joinedK w.z 0 =ᵐ[vol (exterior (5/4))] fun x =>
      project (metricValue w.v x) (matrixField (second w.v) x) :=
    ae_restrict_of_ae (local_projection w.v_smooth w.v_rep)
  have he := (he₀.trans (seed_K_outside d c w.z)).trans he₁
  have he' := Measure.eqOn_of_ae_eq he (matrix_smooth w.k_smooth).continuous.continuousOn
    hc.continuousOn (by rw [(exterior (5/4)).isOpen.interior_eq]; exact subset_closure)
  intro x hx
  exact (entries.symm_apply_apply (w.k x).val).symm.trans (congrArg entries.symm (he' hx))

private theorem scale_in_exterior (hR : 4 ≤ R) :
    ∀ᶠ x in 𝓝ˢ shellA, R • x ∈ (exterior (5/4) : Set X) := by
  refine ((exterior (5/4)).isOpen.preimage
    (show Continuous (fun x : X => R • x) by fun_prop)).mem_nhdsSet.mpr ?_
  intro x hx
  change 5/4 < ‖R • x‖
  rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R)]
  nlinarith [hx.1]

theorem first_rescaled (hR : 4 ≤ R) :
    (fun x => w.g (R • x) - eSym) =ᶠ[𝓝ˢ shellA] Interior.first (rescaleCorrection R w.v) := by
  filter_upwards [scale_in_exterior hR] with x hx using first_exterior w hx

private theorem scale_projection (g U : Matrix3) (a : ℝ) :
    project g (a • U) = a • project g U := by
  have he : (∑ i, ∑ j, g⁻¹ i j * (a • U) i j) = a * (∑ i, ∑ j, g⁻¹ i j * U i j) := by
    simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [project, project, he, smul_sub, smul_smul, mul_left_comm]

theorem projected_rescaled (hR : 4 ≤ R) :
    (fun x => (R • w.k (R • x)).val) =ᶠ[𝓝ˢ shellA] projected (rescaleCorrection R w.v) := by
  filter_upwards [scale_in_exterior hR] with x hx
  have h : matrixField (second (rescaleCorrection R w.v)) x =
      R • matrixField (second w.v) (R • x) := map_smul entries R (second w.v (R • x)).val
  change R • (w.k (R • x)).val = _
  have he : (w.k (R • x)).val = projected w.v (R • x) := projected_exterior w hx
  rw [he, projected, projected, h, scale_projection, map_smul]
  rfl

theorem annulus_norms (hR : 4 ≤ R) (m : ℕ) (α : ℝ) :
    holderNorm shellA m α (fun x => w.g (R • x) - eSym) +
      holderNorm shellA m α (fun x => R • w.k (R • x)) =
    holderNorm shellA m α (Interior.first (rescaleCorrection R w.v)) +
      holderNorm shellA m α (projected (rescaleCorrection R w.v)) := by
  have hk : ContDiff ℝ ∞ (fun x => R • w.k (R • x)) :=
    (w.k_smooth.comp (f := fun x => R • x) (by fun_prop)).const_smul R
  rw [holderNorm_congr m α (first_rescaled w hR), ← holderNorm_sym _ _ _ _ hk,
    holderNorm_congr m α (projected_rescaled w hR)]

end Curvature.Extension.Classical.Final
