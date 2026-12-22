import Curvature.FIO.Oscillation.Compact

/-!
# A linear phase plus a small gradient

For `fio:oscillation`, the frequency difference itself determines
the unit direction. The small first derivative controls its sign.
The bounds on the higher derivatives need only be uniform.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Oscillation
open Initial.PhaseExponential (e)

set_option maxHeartbeats 480000

variable {P : X → ℝ} {u : X → ℂ} {A : ℝ} {v ξ : X}

theorem Control.constant (v : X) (c : ℝ) (n : ℕ) :
    Control v (fun _ => c) n ‖c‖ := by
  have he (r : ℝ) : dir v (fun _ => r) = fun _ => 0 :=
    funext fun _ => by rw [dir,fderiv_const_apply,zero_apply]
  refine ⟨contDiff_const,fun j _ x => ?_⟩
  cases j with
  | zero => exact le_rfl
  | succ k =>
    rw [Function.iterate_succ_apply,he,Function.iterate_fixed (he 0)]
    simp

theorem unit_direction (hξ : ξ ≠ 0) :
    ∃ v : X, ‖v‖ = 1 ∧ ⟪v,ξ⟫ = ‖ξ‖ := by
  have hh := norm_pos_iff.mpr hξ
  refine ⟨‖ξ‖⁻¹ • ξ,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),inv_mul_cancel₀ hh.ne']
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hh.ne']

theorem linear_dir (v ξ : X) (hp : ContDiff ℝ ∞ P) :
    dir v (fun x => ⟪x,ξ⟫ + P x) = (fun _ => ⟪v,ξ⟫) + dir v P := by
  let T : X →L[ℝ] ℝ := innerSL ℝ ξ
  have he : (fun x => ⟪x,ξ⟫ + P x) = T + P := by
    funext x
    rw [real_inner_comm]
    rfl
  rw [he]
  funext x
  rw [dir,fderiv_add T.differentiableAt (hp.differentiable (by simp) x),T.fderiv,add_apply,
    Pi.add_apply,real_inner_comm ξ]
  rfl

theorem phase_direction (hp : ContDiff ℝ ∞ P) (hξ : ξ ≠ 0)
    (hl : ∀ x, ‖fderiv ℝ P x‖ ≤ (1/2:ℝ) * ‖ξ‖)
    (hn : ∀ j ≤ 8, ∀ x, ‖iteratedFDeriv ℝ j P x‖ ≤ A*‖ξ‖) :
    ∃ v : X, ‖v‖ = 1 ∧
      (∀ x, (1/2:ℝ)*‖ξ‖ ≤ dir v (fun y => ⟪y,ξ⟫ + P y) x) ∧
      ∀ j ≤ 7, ∀ x, ‖(dir v)^[j+1] (fun y => ⟪y,ξ⟫ + P y) x‖ ≤ (1+A)*‖ξ‖ := by
  obtain ⟨v,hv,he⟩ := unit_direction hξ
  refine ⟨v,hv,?_,?_⟩
  · intro x
    have hh : |dir v P x| ≤ (1/2:ℝ)*‖ξ‖ :=
      ((fderiv ℝ P x).le_opNorm v).trans (by rw [hv,mul_one]; exact hl x)
    rw [linear_dir _ _ hp,he,Pi.add_apply]
    linarith only [(abs_le.mp hh).1]
  · have hh : Control v (dir v P) 7 (A*‖ξ‖) := by
      refine ⟨smooth_dir v hp,fun j hj x => ?_⟩
      rw [← Function.iterate_succ_apply]
      exact (directional_le hv hp _ _).trans (hn _ (by omega) x)
    have ht := (Control.constant v ‖ξ‖ 7).add hh
    intro j hj x
    rw [Function.iterate_succ_apply,linear_dir _ _ hp,he,add_mul,one_mul]
    simpa only [Real.norm_of_nonneg (norm_nonneg ξ)] using ht.bound j hj x

theorem shifted_decay (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : X) (P : X → ℝ), ContDiff ℝ ∞ P →
      (∀ x, ‖fderiv ℝ P x‖ ≤ (1/2:ℝ) * ‖ξ‖) →
      (∀ j ≤ 8, ∀ x, ‖iteratedFDeriv ℝ j P x‖ ≤ A*‖ξ‖) →
      ‖integral (fun x => ⟪x,ξ⟫ + P x) u‖ ≤ C * ((1+‖ξ‖)^7)⁻¹ := by
  obtain ⟨C,hC,h⟩ := compact_decay hu hk 7 (by norm_num : (0:ℝ) < 1/2) (1+A)
  refine ⟨C,hC,fun ξ P hp hl hn => h _ _ ((contDiff_id.inner ℝ contDiff_const).add hp)
    (norm_nonneg _) ?_⟩
  intro hξ
  exact phase_direction hp (norm_pos_iff.mp (zero_lt_one.trans_le hξ)) hl hn

end Curvature.FIO.Oscillation
