import Curvature.Parabolic.Continuation.GN.Calculus.Power
import Curvature.Parabolic.Continuation.Ordered

/-!
# Pointwise divergence estimate for plane interpolation

In `sc:paracont:gn` the two fluxes are the pairings of U with the
components of the vector power of its gradient. Cauchy–Schwarz
for the two directional norms costs exactly the square root of two.
-/

open Filter
open scoped Real RealInnerProductSpace ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.GN
open Graph (Plane)
open Sobolev (Gradient classicalGradient axis)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
private theorem sum_pair (B : Gradient 2 V) :
    ∑ i, ‖B i‖ ≤ √2 * ‖B‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),Sobolev.gradient_norm_sq,
    Fin.sum_univ_two,Fin.sum_univ_two]
  nlinarith only [sq_nonneg (‖B 0‖ - ‖B 1‖)]

private theorem sum_power {p : ℝ} (hp : 2 < p) (W : Gradient 2 V) :
    ∑ i, ⟪W i,power (p-2) W i⟫ = ‖W‖ ^ p := by
  calc
    _ = ∑ i, ‖W‖ ^ (p-2) * ‖W i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ⟪W i,‖W‖ ^ (p-2) • W i⟫ = _
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    _ = _ := by
      rw [← Finset.mul_sum,← Sobolev.gradient_norm_sq,← Real.rpow_two,
        ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num),
        sub_add_cancel]

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem divergence {U : Plane → V} (hu : ContDiff ℝ ∞ U) {p : ℝ} (hp : 2 < p) :
    let W := classicalGradient U
    let B := classicalGradient W
    ∃ Y : Fin 2 → Plane → ℝ, (∀ i, ContDiff ℝ 1 (Y i)) ∧
      (∀ i x, |Y i x| ≤ ‖U x‖ * ‖W x‖ ^ (p-1)) ∧
      ∀ x, |(∑ i, fderiv ℝ (Y i) x (axis i)) - ‖W x‖ ^ p| ≤
        √2 * (p-1) * (‖U x‖ * ‖B x‖ * ‖W x‖ ^ (p-2)) := by
  intro W B
  have hq : 0 < p-2 := sub_pos.mpr hp
  let L (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => V) i
  let F (i : Fin 2) (x : Plane) := L i (power (p-2) (W x))
  have hW : ContDiff ℝ 1 W := (Ordered.gradient_smooth hu).of_le (by simp)
  have hF (i : Fin 2) : ContDiff ℝ 1 (F i) :=
    (L i).contDiff.comp ((power_smooth hq).comp hW)
  refine ⟨fun i x => ⟪U x,F i x⟫,fun i => (hu.of_le (by simp)).inner ℝ (hF i),?_,?_⟩
  · intro i x
    refine (abs_real_inner_le_norm (U x) (F i x)).trans (mul_le_mul_of_nonneg_left ?_
      (norm_nonneg _))
    refine (PiLp.norm_apply_le (power (p-2) (W x)) i).trans_eq ?_
    rw [norm_power,← Real.rpow_add_one' (norm_nonneg _) (by linarith),
      show p-2+1 = p-1 by ring]
  intro x
  let D (i : Fin 2) := fderiv ℝ (F i) x (axis i)
  have hd (i : Fin 2) : ‖D i‖ ≤ (p-1) * ‖W x‖ ^ (p-2) * ‖B x i‖ := by
    have hh := DFunLike.congr_fun ((L i).hasFDerivAt.comp x
      (((power_smooth hq).differentiable one_ne_zero (W x)).hasFDerivAt.comp x
        (hW.differentiable one_ne_zero x).hasFDerivAt)).fderiv (axis i)
    change D i = (fderiv ℝ (power (p-2)) (W x) (B x i)) i at hh
    rw [hh]
    refine (PiLp.norm_apply_le _ i).trans ?_
    rw [show p-1 = p-2+1 by ring]
    exact (fderiv ℝ (power (p-2)) (W x)).le_of_opNorm_le (power_bound hq _) (B x i)
  have he (i : Fin 2) : fderiv ℝ (fun y => ⟪U y,F i y⟫) x (axis i) =
      ⟪U x,D i⟫ + ⟪W x i,power (p-2) (W x) i⟫ :=
    fderiv_inner_apply ℝ (hu.differentiable (by simp) x)
      ((hF i).differentiable one_ne_zero x) (axis i)
  simp_rw [he]
  rw [Finset.sum_add_distrib,sum_power hp,add_sub_cancel_right]
  calc
    _ ≤ ∑ i : Fin 2, |⟪U x,D i⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ‖U x‖ * ((p-1) * ‖W x‖ ^ (p-2) * ‖B x i‖) :=
      Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _))
    _ ≤ ‖U x‖ * ((p-1) * ‖W x‖ ^ (p-2) * (√2 * ‖B x‖)) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_pair (B x))
        (mul_nonneg (by linarith) (by positivity))) (norm_nonneg _)
    _ = _ := by ring

end Curvature.Parabolic.Continuation.GN
