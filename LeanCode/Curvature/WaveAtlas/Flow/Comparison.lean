import Curvature.WaveAtlas.Flow.Maps
import Mathlib.Analysis.ODE.Gronwall

/-!
# Comparing trajectories in either direction

For `st:fd203-3:flow`, Grönwall on the affine parameter from
s to t gives the same exponential factor for s ≤ t and t ≤ s.
Taking s or t equal to zero gives both Lipschitz estimates with
the same constant, even for coincident labels.
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Weighted (X)
open Einstein (point spacetime spacePart Sym)
open Einstein.CanonicalData (Field)
open Einstein.Iteration (openSlab isOpen_openSlab)
open Einstein.NormalFlow (W V gradient)

namespace Flow

theorem comparison {T s t K : ℝ} {w d : ℝ → X}
    (hs : s ∈ Ioo (-T) T) (ht : t ∈ Ioo (-T) T)
    (hd : ∀ r ∈ Ioo (-T) T, HasDerivAt w (d r) r)
    (hb : ∀ r ∈ Ioo (-T) T, ‖d r‖ ≤ K * ‖w r‖) :
    ‖w t‖ ≤ Real.exp (K * |t-s|) * ‖w s‖ := by
  let τ : ℝ → ℝ := fun r => s + r*(t-s)
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : τ r ∈ Ioo (-T) T := by
    have hc : Convex ℝ (Ioo (-T) T) := convex_Ioo _ _
    have hi := hc hs ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
    rwa [show τ r = (1-r) • s + r • t by simp only [τ,smul_eq_mul]; ring]
  have h (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (w ∘ τ) ((t-s) • d (τ r)) r := by
    have hτ : HasDerivAt τ (t-s) r := by
      simpa only [one_mul] using (((hasDerivAt_id' r).mul_const (t-s)).const_add s)
    exact (hd _ (he r hr)).scomp _ hτ
  have hc : ContinuousOn (w ∘ τ) (Icc (0:ℝ) 1) :=
    fun r hr => (h r hr).continuousAt.continuousWithinAt
  have hm (r) (hr : r ∈ Ico (0:ℝ) 1) :
      ‖(t-s) • d (τ r)‖ ≤ K * |t-s| * ‖(w ∘ τ) r‖ + 0 := by
    rw [norm_smul,Real.norm_eq_abs,add_zero,mul_comm K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ (he r (Ico_subset_Icc_self hr))) (abs_nonneg _)
  have h₁ := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (f' := fun r => (t-s) • d (τ r)) (fun r hr =>
      (h r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    le_rfl hm 1 (right_mem_Icc.mpr zero_le_one)
  have h₀ : τ 0 = s := by simp [τ]
  have h' : τ 1 = t := by simp [τ]
  simpa only [Function.comp_apply,h₀,h',one_mul,sub_zero,gronwallBound_ε0,mul_one,
    mul_comm (‖w s‖)] using h₁

end Flow

namespace Patch
open Flow
variable {Λ T J : ℝ} {Ω : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    (P : Patch Λ T J Ω h k G) {t : ℝ} {x y : X}

include P

theorem lipschitz_pos : 0 < L₁ Λ J :=
  mul_pos (mul_pos (pow_pos P.flow_setting.positive _) (zero_lt_one.trans_le P.bound))
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))

theorem flow_compare {s : ℝ} (hs : s ∈ Ioo (-T) T) (ht : t ∈ Ioo (-T) T)
    (x y : X) :
    ‖P.Y (t,x) - P.Y (t,y)‖ ≤ Real.exp (L₁ Λ J * |t-s|) * ‖P.Y (s,x) - P.Y (s,y)‖ :=
  comparison (w := fun r => P.Y (r,x) - P.Y (r,y))
    (d := fun r => W G (r,P.Y (r,x)) - W G (r,P.Y (r,y))) hs ht
    (fun _ hr => (P.Y_derivative hr x).sub (P.Y_derivative hr y))
    (fun _ hr => P.W_lipschitz hr _ _)

theorem distortion (ht : t ∈ Ioo (-T) T) :
    Real.exp (L₁ Λ J * |t|) ≤ E Λ T J :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le P.lipschitz_pos.le)

theorem Y_lipschitz (ht : t ∈ Ioo (-T) T) (x y : X) :
    ‖P.Y (t,x) - P.Y (t,y)‖ ≤ E Λ T J * ‖x-y‖ := by
  have hh := P.flow_compare P.flow_setting.zero ht x y
  rw [P.Y_zero,P.Y_zero,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (P.distortion ht) (norm_nonneg _))

theorem Xinv_lipschitz (ht : t ∈ Ioo (-T) T) (x y : X) :
    ‖P.Xinv (t,x) - P.Xinv (t,y)‖ ≤ E Λ T J * ‖x-y‖ := by
  have hh := P.flow_compare ht P.flow_setting.zero (P.Xinv (t,x)) (P.Xinv (t,y))
  rw [P.Y_zero,P.Y_zero,P.Y_Xinv ht,P.Y_Xinv ht,zero_sub,abs_neg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (P.distortion ht) (norm_nonneg _))

theorem Y_spatial (ht : t ∈ Ioo (-T) T) (x : X) :
    ‖fderiv ℝ (fun y => P.Y (t,y)) x‖ ≤ E Λ T J :=
  norm_fderiv_le_of_lip' ℝ (Real.exp_pos _).le (.of_forall fun y => P.Y_lipschitz ht y x)

theorem Xinv_spatial (ht : t ∈ Ioo (-T) T) (x : X) :
    ‖fderiv ℝ (fun y => P.Xinv (t,y)) x‖ ≤ E Λ T J :=
  norm_fderiv_le_of_lip' ℝ (Real.exp_pos _).le (.of_forall fun y => P.Xinv_lipschitz ht y x)

end Patch
end Curvature.WaveAtlas
