import Curvature.FIO.CutoffInverse.Projection
import Curvature.FIO.CutoffInverse.Identity

/-!
# Bijectivity of a finite scalar cutoff

First part of `sc:fio:actual-inverse`. The branch is a compactly
supported kernel perturbation of the flat Fourier inverse. The
square-sum estimate excludes a proper closed range whenever the
lower bound of the translated cube argument is available.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.CutoffInverse
open Branch (Data Sign)
open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Sobolev (pairing l2_norm_sq l2_sq_integrable)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (n : ℕ+) (M : Scalar →L[ℂ] Scalar)
    (hM : ∀ f : D, ⇑(M f.val) =ᵐ[volume] d.M σ n f)
    (hl : ∀ f : Scalar, 1/2 * ‖f‖ ≤ ‖M f‖)

include hM hl

theorem bijective : Function.Bijective M := by
  let T := frequency.toContinuousLinearEquiv.toContinuousLinearMap.comp M
  have ht (f : Scalar) : 1/2 * ‖f‖ ≤ ‖T f‖ :=
    (hl f).trans_eq (frequency.norm_map (M f)).symm
  have ho : Function.Surjective T :=
    onto T (by norm_num : (0:ℝ) < 1/2) ht (A := cost d n)
      (fun _ hu m => sum_bound d σ n M hM (Finset.range m) hu)
  refine ⟨(Operator.closed_range M (by norm_num : (0:ℝ) < 1/2) hl).1,fun y => ?_⟩
  obtain ⟨x,hx⟩ := ho (frequency y)
  exact ⟨x,frequency.injective hx⟩

theorem equiv :
    ∃ U : Scalar ≃L[ℂ] Scalar, (∀ f, U f = M f) ∧ ‖U.symm.toContinuousLinearMap‖ ≤ 2 := by
  have hb := bijective d σ n M hM hl
  let U := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  refine ⟨U,fun _ => rfl,U.symm.toContinuousLinearMap.opNorm_le_bound (by norm_num) ?_⟩
  intro y
  have he : M (U.symm y) = y := U.apply_symm_apply y
  have hh := hl (U.symm y)
  rw [he] at hh
  change ‖U.symm y‖ ≤ _
  linarith

theorem finite :
    Function.Bijective M ∧ ∃ R : Scalar →L[ℂ] Scalar,
      (∀ f, R (M f) = f) ∧ (∀ y, M (R y) = y) ∧ ‖R‖ ≤ 2 := by
  obtain ⟨U,he,hu⟩ := equiv d σ n M hM hl
  refine ⟨bijective d σ n M hM hl,U.symm.toContinuousLinearMap,fun f => ?_,fun y => ?_,hu⟩
  · rw [← he]
    exact U.symm_apply_apply f
  rw [← he]
  exact U.apply_symm_apply y

end Curvature.FIO.CutoffInverse
