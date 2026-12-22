import Curvature.FIO.Oscillation.Directional

/-!
# Reciprocal of the normalized phase derivative

In `fio:oscillation` divide the directional derivative by the
frequency scale. Its reciprocal then has bounds independent of
the scale. Differentiate the product with the reciprocal using
the same constant direction at every step.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Oscillation
open Initial.PhaseExponential (e)

set_option maxHeartbeats 480000

variable {v : X} {P : X → ℝ} {f : X → ℂ} {n : ℕ} {c L A : ℝ}

theorem dir_inv (v : X) (hf : ContDiff ℝ ∞ f) (hn : ∀ x, f x ≠ 0) :
    dir v f⁻¹ = -(dir v f * (f⁻¹ * f⁻¹)) := by
  have hi : ContDiff ℝ ∞ f⁻¹ := hf.inv hn
  have ha := dir_mul v hf hi
  rw [show f * f⁻¹ = (fun _ => (1:ℂ)) from funext fun x => mul_inv_cancel₀ (hn x)] at ha
  funext x
  have hh := congrFun ha x
  change dir v (fun _ => (1:ℂ)) x = _ at hh
  rw [dir,fderiv_const_apply,zero_apply] at hh
  simp only [Pi.add_apply,Pi.mul_apply,Pi.inv_apply] at hh
  simp only [Pi.neg_apply,Pi.mul_apply,Pi.inv_apply]
  have hx := hn x
  field_simp at hh ⊢
  linear_combination -hh

def invCost (c A : ℝ) : ℕ → ℝ
  | 0 => c⁻¹
  | n+1 => max c⁻¹ (2^n * A * (2^n * invCost c A n * invCost c A n))

theorem Control.inverse (hf : Control v f n A) (hc : 0 < c) (hl : ∀ x, c ≤ ‖f x‖) :
    Control v f⁻¹ n (invCost c A n) := by
  have hn (x) : f x ≠ 0 := norm_ne_zero_iff.mp (hc.trans_le (hl x)).ne'
  have hb (x) : ‖f⁻¹ x‖ ≤ c⁻¹ := by
    rw [Pi.inv_apply,norm_inv]
    exact inv_anti₀ hc (hl x)
  induction n with
  | zero => exact start (hf.smooth.inv hn) hb
  | succ n ih =>
    have hg := ih (hf.mono (Nat.le_succ n))
    rw [invCost]
    refine step (hf.smooth.inv hn) (fun x => (hb x).trans (le_max_left ..)) ?_
    rw [dir_inv v hf.smooth hn]
    exact (hf.next.mul (hg.mul hg)).neg.enlarge (le_max_right ..)

def rate (v : X) (P : X → ℝ) (L : ℝ) (x : X) : ℂ :=
  ↑(L⁻¹ * dir v P x)

theorem iterate_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : X) (T : E →L[ℝ] F)
    {u : X → E} (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    (dir v)^[n] (T ∘ u) = T ∘ (dir v)^[n] u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have he : dir v (T ∘ u) = T ∘ dir v u := by
      funext x
      exact DFunLike.congr_fun
        (T.hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv v
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,he,ih (smooth_dir v hu)]

theorem rate_control (hL : 0 < L) (hp : ContDiff ℝ ∞ P)
    (h : ∀ j ≤ n, ∀ x, ‖(dir v)^[j+1] P x‖ ≤ A*L) :
    Control v (rate v P L) n A := by
  let T := L⁻¹ • Complex.ofRealCLM
  have he : rate v P L = T ∘ dir v P := by
    funext x
    simp [rate,T,Complex.real_smul]
  rw [he]
  refine ⟨T.contDiff.comp (smooth_dir v hp),fun j hj x => ?_⟩
  rw [iterate_map v T (smooth_dir v hp),Function.comp_apply,← Function.iterate_succ_apply]
  have ht (r : ℝ) : ‖T r‖ = L⁻¹ * ‖r‖ := by
    simp [T,hL.le]
  rw [ht,inv_mul_le_iff₀ hL,mul_comm L]
  exact h j hj x

theorem rate_lower (hL : 0 < L) (h : ∀ x, c*L ≤ dir v P x) (x : X) :
    c ≤ ‖rate v P L x‖ := by
  rw [rate,Complex.norm_real,Real.norm_eq_abs]
  exact (le_inv_mul_iff₀ hL |>.mpr ((mul_comm L c).trans_le (h x))).trans (le_abs_self _)

end Curvature.FIO.Oscillation
