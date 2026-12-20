import Curvature.Extension.Radial.RightInverse.Representation
import Curvature.Extension.Radial.RightInverse.Equations

/-!
# The two simultaneous constraint equations

The identity before imposing the exterior condition is the translated
radial step times the source. When the source vanishes on the open unit
ball, the unshifted operator solves both equations globally and preserves
this vanishing condition.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Radial

open Weighted Classical
open scoped RightInverse

theorem kernel_inverse (a : Dir) (u : Y) : Residual.L0 (scalarBound.kernelOp a u) = u := by
  rw [Residual.L0_apply, ScalarBound.kernelOp_fst, ScalarBound.kernelOp_snd,
    ScalarBound.scalar_inverse, ScalarBound.vector_inverse]
  rfl

theorem L0_weightedSum (b : Dir → X →ᵇ ℝ) (u : Y) :
    Residual.L0 (weightedSum b u) = sourceMultiplier (∑ a, b a) u := by
  have he : sourceMultiplier (∑ a, b a) u = ∑ a, sourceMultiplier (b a) u :=
    map_sum (sourceMultiplier.flip u) b Finset.univ
  have hl := map_sum Residual.L0
    (fun a => scalarBound.kernelOp a (sourceMultiplier (b a) u)) Finset.univ
  exact hl.trans ((Finset.sum_congr rfl fun a _ => kernel_inverse a
    (sourceMultiplier (b a) u)).trans he.symm)

theorem L0_Q (χ : Transition) (h : X) (u : Y) :
    Residual.L0 (Q χ h u) = sourceMultiplier (∑ a, shifted χ a h) u := by
  rw [Q_apply, L0_weightedSum]

theorem sum_shifted (χ : Transition) (h x : X) :
    (∑ a, shifted χ a h) x = χ (2 * ‖x + h‖ - 1) := by
  have he := map_sum (BoundedContinuousFunction.evalCLM ℝ x : (X →ᵇ ℝ) →L[ℝ] ℝ)
    (fun a => shifted χ a h) Finset.univ
  exact he.trans (sum_theta χ (x + h))

theorem L0_Q_repr (χ : Transition) (h : X) (u : Y) :
    L ⊤ (matrixField (Q χ h u).val.fst.repr) =ᵐ[volume]
      (fun x => χ (2 * ‖x + h‖ - 1) • u.fst.repr x) ∧
    D ⊤ (matrixField (Q χ h u).val.snd.repr) =ᵐ[volume]
      (fun x => χ (2 * ‖x + h‖ - 1) • u.snd.repr x) := by
  obtain ⟨hl, hd⟩ := Residual.L0_repr (Q χ h u)
  rw [L0_Q, sourceMultiplier_apply] at hl hd
  refine ⟨hl.symm.trans ?_, hd.symm.trans ?_⟩
  · simpa only [sum_shifted] using! multiply_repr (∑ a, shifted χ a h) u.fst
  · simpa only [sum_shifted] using! multiply_repr (∑ a, shifted χ a h) u.snd

theorem multiplier_exterior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (χ : Transition) {u : Z E} (hu : Outside u.repr) :
    multiply (∑ a, shifted χ a 0) u = u := by
  apply Space.ext
  apply ae_restrict_of_ae
  filter_upwards [multiply_repr (∑ a, shifted χ a 0) u,
    (ae_restrict_iff' (s := innerBall) measurableSet_ball).mp hu] with x hx h
  rw [hx, sum_shifted, add_zero]
  by_cases hb : x ∈ innerBall
  · rw [show u.repr x = 0 from h hb, smul_zero]
  have hr : 1 ≤ ‖x‖ := by simpa [innerBall, Metric.mem_ball] using hb
  rw [χ.one (by linarith : 1 ≤ 2 * ‖x‖ - 1), one_smul]

theorem Q_right_inverse (χ : Transition) {u : Y} (hu : ExteriorSource u) :
    Residual.L0 (Q χ 0 u) = u := by
  rw [L0_Q, sourceMultiplier_apply, multiplier_exterior χ hu.1, multiplier_exterior χ hu.2]
  rfl

theorem Q_solves (χ : Transition) {u : Y} (hu : ExteriorSource u) :
    ExteriorCorrection (Q χ 0 u) ∧
    L ⊤ (matrixField (Q χ 0 u).val.fst.repr) =ᵐ[volume] u.fst.repr ∧
    D ⊤ (matrixField (Q χ 0 u).val.snd.repr) =ᵐ[volume] u.snd.repr := by
  have he := Residual.L0_repr (Q χ 0 u)
  rw [Q_right_inverse χ hu] at he
  exact ⟨Q_exterior χ hu, he.1.symm, he.2.symm⟩

end Curvature.Extension.Radial
