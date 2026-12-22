import Curvature.FIO.Coupled.Fourier
import Curvature.Initial.PhaseExponential
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform estimates along one constant direction

For `fio:oscillation`, the derivative direction may vary between
integrals. Each product estimate uses only derivatives along that
direction, through the indicated order.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Oscillation
open Initial.PhaseExponential (e)

set_option maxHeartbeats 480000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : X} {f : X → E} {A B : ℝ} {n : ℕ}

def dir (v : X) (f : X → E) (x : X) := fderiv ℝ f x v

theorem smooth_dir (v : X) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dir v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem iterate_eq (hf : ContDiff ℝ ∞ f) (v : X) (n : ℕ) (x : X) :
    (dir v)^[n] f x = iteratedFDeriv ℝ n f x (fun _ => v) := by
  induction n generalizing x with
  | zero => rw [Function.iterate_zero_apply,iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hd := (hf.contDiffAt (x := x)).differentiableAt_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
    rw [Function.iterate_succ_apply',dir,funext ih,hd.iteratedFDeriv_succ_apply_left']
    rfl

theorem directional_le (hv : ‖v‖ = 1) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) :
    ‖(dir v)^[n] f x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  rw [iterate_eq hf]
  simpa only [hv,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ n f x).le_opNorm (fun _ => v)

theorem dir_mul {f g : X → ℂ} (v : X) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dir v (f*g) = f * dir v g + g * dir v f := by
  funext x
  rw [dir,fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  rfl

/-- Smoothness and a common bound on the first n directional derivatives
and the value. -/
structure Control (v : X) (f : X → E) (n : ℕ) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ j ≤ n, ∀ x, ‖(dir v)^[j] f x‖ ≤ A

namespace Control

theorem value (h : Control v f n A) (x : X) : ‖f x‖ ≤ A := h.bound 0 (Nat.zero_le _) x

theorem nonneg (h : Control v f n A) : 0 ≤ A := (norm_nonneg _).trans (h.value 0)

theorem mono (h : Control v f n A) {m : ℕ} (hm : m ≤ n) : Control v f m A :=
  ⟨h.smooth,fun j hj => h.bound j (hj.trans hm)⟩

theorem enlarge (h : Control v f n A) (hA : A ≤ B) : Control v f n B :=
  ⟨h.smooth,fun j hj x => (h.bound j hj x).trans hA⟩

theorem next (h : Control v f (n+1) A) : Control v (dir v f) n A := by
  refine ⟨smooth_dir v h.smooth,fun j hj x => ?_⟩
  simpa only [Function.iterate_succ_apply] using h.bound (j+1) (Nat.succ_le_succ hj) x

theorem start (hf : ContDiff ℝ ∞ f) (h : ∀ x, ‖f x‖ ≤ A) : Control v f 0 A :=
  ⟨hf,fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; exact h⟩

theorem step (hf : ContDiff ℝ ∞ f) (h : ∀ x, ‖f x‖ ≤ A)
    (hd : Control v (dir v f) n A) : Control v f (n+1) A := by
  refine ⟨hf,fun j hj x => ?_⟩
  cases j with
  | zero => exact h x
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact hd.bound k (Nat.le_of_succ_le_succ hj) x

theorem add {g : X → E} (hf : Control v f n A) (hg : Control v g n B) :
    Control v (f+g) n (A+B) := by
  induction n generalizing f g with
  | zero =>
    exact start (hf.smooth.add hg.smooth) fun x =>
      (norm_add_le ..).trans (add_le_add (hf.value x) (hg.value x))
  | succ n ih =>
    refine step (hf.smooth.add hg.smooth) (fun x =>
      (norm_add_le ..).trans (add_le_add (hf.value x) (hg.value x))) ?_
    have he : dir v (f+g) = dir v f + dir v g := by
      funext x
      rw [dir,fderiv_add (hf.smooth.differentiable (by simp) x)
        (hg.smooth.differentiable (by simp) x),add_apply]
      rfl
    rw [he]
    exact ih hf.next hg.next

theorem neg (hf : Control v f n A) : Control v (-f) n A := by
  induction n generalizing f with
  | zero => exact start hf.smooth.neg fun x => (norm_neg _).trans_le (hf.value x)
  | succ n ih =>
    refine step hf.smooth.neg (fun x => (norm_neg _).trans_le (hf.value x)) ?_
    have he : dir v (-f) = -dir v f := by
      funext x
      rw [dir,fderiv_neg,neg_apply]
      rfl
    rw [he]
    exact ih hf.next

theorem mul {f g : X → ℂ} (hf : Control v f n A) (hg : Control v g n B) :
    Control v (f*g) n (2^n*A*B) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  induction n generalizing f g A B with
  | zero =>
    rw [pow_zero,one_mul]
    exact start (hf.smooth.mul hg.smooth) fun x =>
      (norm_mul_le ..).trans (mul_le_mul (hf.value x) (hg.value x) (norm_nonneg _) ha)
  | succ n ih =>
    refine step (hf.smooth.mul hg.smooth) (fun x => ?_) ?_
    · refine (norm_mul_le ..).trans (mul_le_mul ?_ (hg.value x) (norm_nonneg _) (by positivity))
      exact (hf.value x).trans (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num)))
    rw [dir_mul v hf.smooth hg.smooth]
    have h₁ := ih (hf.mono (Nat.le_succ n)) hg.next ha hb
    have h₂ := ih (hg.mono (Nat.le_succ n)) hf.next hb ha
    exact (h₁.add h₂).enlarge (le_of_eq (by ring))

end Control
end Curvature.FIO.Oscillation
