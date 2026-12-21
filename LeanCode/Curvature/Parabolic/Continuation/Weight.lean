import Curvature.Parabolic.Continuation.Background
import Curvature.Parabolic.GraphSetting
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives of polynomial weights on the plane

Lemma 21.13 (`st:fm023-2:power-derivatives`). The degree of each
product is the sum of the weight exponent and its polynomial
degree. Differentiation lowers the degree by one, so no choice
of monomial enumeration enters the bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.Weight
open Sobolev (Domain axis MultiIndex coordinateDirections directional)
open Graph (Plane)

def bracket (y : Plane) := Real.sqrt (1 + ‖y‖^2)
def power (q : ℝ) (y : Plane) := bracket y ^ q

theorem one_le (y : Plane) : 1 ≤ bracket y :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

theorem pos (y : Plane) : 0 < bracket y := zero_lt_one.trans_le (one_le y)

theorem power_pos (q : ℝ) (y : Plane) : 0 < power q y := Real.rpow_pos_of_pos (pos _) _

theorem norm_le (y : Plane) : ‖y‖ ≤ bracket y :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left one_pos.le)

theorem power_eq (q : ℝ) : power q = fun y : Plane => (1 + ‖y‖^2)^(q/2) := by
  funext y
  rw [power,bracket,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
  ring_nf

theorem smooth (q : ℝ) : ContDiff ℝ ∞ (power q) := by
  rw [power_eq]
  exact (contDiff_const.add (contDiff_id.norm_sq ℝ)).rpow_const_of_ne (fun _ => by dsimp; positivity)

theorem derivative (q : ℝ) (v : Plane) :
    (fun y => fderiv ℝ (power q) y v) =
      fun y => q * innerSL ℝ v y * power (q-2) y := by
  rw [power_eq,power_eq]
  funext y
  have hh := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add (1:ℝ)).rpow_const
    (p := q/2) (.inl (by dsimp; positivity))
  rw [hh.fderiv,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,two_smul,innerSL_apply_apply,innerSL_apply_apply,real_inner_comm y v,
    show (q-2)/2 = q/2-1 by ring]
  ring

inductive Term : ℝ → (Plane → ℝ) → Prop
  | zero (s) : Term s (fun _ => 0)
  | const (a) : Term 0 (fun _ => a)
  | linear (L : Plane →L[ℝ] ℝ) : Term 1 L
  | radial (s) : Term s (power s)
  | add {s f g} : Term s f → Term s g → Term s (fun y => f y + g y)
  | mul {s t f g} : Term s f → Term t g → Term (s+t) (fun y => f y * g y)

namespace Term
variable {s : ℝ} {f : Plane → ℝ}

theorem differentiable (h : Term s f) : Differentiable ℝ f := by
  induction h with
  | zero => exact differentiable_const _
  | const => exact differentiable_const _
  | linear L => exact L.differentiable
  | radial q => exact (smooth q).differentiable (by simp)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem bound (h : Term s f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |f y| ≤ C * power s y := by
  induction h with
  | zero => exact ⟨0,le_rfl,fun _ => by simp⟩
  | const a => exact ⟨|a|,abs_nonneg _,fun y => by simp [power]⟩
  | linear L =>
    refine ⟨‖L‖,norm_nonneg _,fun y => ?_⟩
    rw [power,Real.rpow_one,← Real.norm_eq_abs]
    exact (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left (norm_le y) (norm_nonneg _))
  | radial q => exact ⟨1,zero_le_one,fun y => by rw [abs_of_pos (power_pos _ _),one_mul]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨C,hC,hc⟩ := h₁
    obtain ⟨D,hD,hd⟩ := h₂
    exact ⟨C+D,add_nonneg hC hD,fun y => (abs_add_le _ _).trans
      ((add_le_add (hc y) (hd y)).trans_eq (add_mul ..).symm)⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨C,hC,hc⟩ := h₁
    obtain ⟨D,hD,hd⟩ := h₂
    refine ⟨C*D,mul_nonneg hC hD,fun y => ?_⟩
    rw [abs_mul]
    refine (mul_le_mul (hc y) (hd y) (abs_nonneg _) ((abs_nonneg _).trans (hc y))).trans_eq ?_
    rw [mul_mul_mul_comm,power,power,power,Real.rpow_add (pos y)]

theorem diff (h : Term s f) (v : Plane) : Term (s-1) (fun y => fderiv ℝ f y v) := by
  induction h with
  | zero s =>
    simpa only [fderiv_fun_const,Pi.zero_apply,_root_.zero_apply] using (zero (s-1))
  | const a =>
    simp only [fderiv_fun_const,Pi.zero_apply,_root_.zero_apply]
    apply zero
  | linear L =>
    simp only [L.fderiv,sub_self]
    exact const _
  | radial q =>
    rw [derivative,show q-1 = 0+1+(q-2) by ring]
    exact ((const q).mul (linear (innerSL ℝ v))).mul (radial (q-2))
  | add hf hg ih₁ ih₂ =>
    simp only [fderiv_fun_add (hf.differentiable _) (hg.differentiable _),
      _root_.add_apply]
    exact ih₁.add ih₂
  | @mul a b f g hf hg ih₁ ih₂ =>
    simp only [fderiv_fun_mul (hf.differentiable _) (hg.differentiable _),
      _root_.add_apply,_root_.smul_apply,smul_eq_mul]
    refine add ?_ ?_
    · rw [show a+b-1 = a+(b-1) by ring]
      exact hf.mul ih₂
    · rw [show a+b-1 = b+(a-1) by ring]
      exact hg.mul ih₁

theorem directions (h : Term s f) (w : List Plane) : Term (s-w.length) (directional w f) := by
  induction w with
  | nil => simpa [directional] using h
  | cons v w ih =>
    rw [List.length_cons,Nat.cast_succ,← sub_sub,directional]
    exact ih.diff v

end Term

theorem derivatives (q : ℝ) (ν : MultiIndex 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |directional (coordinateDirections ν) (power q) y| ≤
      C * bracket y ^ (q - ((∑ i, ν i : ℕ):ℝ)) := by
  have h := ((Term.radial q).directions (coordinateDirections ν)).bound
  rw [Sobolev.coordinateDirections_length] at h
  exact h

end Curvature.Parabolic.Continuation.Weight
