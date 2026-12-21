import Curvature.Weighted.Elliptic.Low.Derivative
import Curvature.Weighted.Elliptic.Operator
import Curvature.Calculus.WeakProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scalar profiles of the logarithmic weight

In `st:weighted-elliptic-b:conjugation` use the same second-order
chain rule for exponentials and for the two bounded functions
sine and cosine.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)

structure Profile (p : ℝ) where
  f : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  first : ∀ t, HasDerivAt f (d t) t
  second : ∀ t, HasDerivAt d (dd t) t
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |f t| ≤ C * Real.exp (p*t) ∧
    |d t| ≤ C * Real.exp (p*t) ∧ |dd t| ≤ C * Real.exp (p*t)

namespace Profile

def exponential (p : ℝ) : Profile p where
  f t := Real.exp (p*t)
  d t := p * Real.exp (p*t)
  dd t := p^2 * Real.exp (p*t)
  smooth := by fun_prop
  first t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul p).exp
  second t := by
    simpa [pow_two,mul_assoc,mul_left_comm,mul_comm] using
      (((hasDerivAt_id' t).const_mul p).exp.const_mul p)
  growth := by
    refine ⟨1 + |p| + p^2,by positivity,fun t => ?_⟩
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos (p*t)),abs_of_nonneg (sq_nonneg p)]
    refine ⟨le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [abs_nonneg p,sq_nonneg p]),?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg p]) (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg p]) (Real.exp_pos _).le

def cosine : Profile 0 where
  f := Real.cos
  d := fun t => -Real.sin t
  dd := fun t => -Real.cos t
  smooth := by fun_prop
  first := Real.hasDerivAt_cos
  second t := (Real.hasDerivAt_sin t).neg
  growth := ⟨1,zero_le_one,fun t => by
    simpa only [zero_mul,Real.exp_zero,one_mul,abs_neg] using And.intro (Real.abs_cos_le_one t)
      (And.intro (Real.abs_sin_le_one t) (Real.abs_cos_le_one t))⟩

def sine : Profile 0 where
  f := Real.sin
  d := Real.cos
  dd := fun t => -Real.sin t
  smooth := by fun_prop
  first := Real.hasDerivAt_sin
  second := Real.hasDerivAt_cos
  growth := ⟨1,zero_le_one,fun t => by
    simpa only [zero_mul,Real.exp_zero,one_mul,abs_neg] using And.intro (Real.abs_sin_le_one t)
      (And.intro (Real.abs_cos_le_one t) (Real.abs_sin_le_one t))⟩

variable {p : ℝ} (P : Profile p) {φ : X → ℝ} {x : X}

theorem chain (h : DifferentiableAt ℝ φ x) (v : X) :
    fderiv ℝ (P.f ∘ φ) x v = P.d (φ x) * fderiv ℝ φ x v :=
  congrArg (fun L : X →L[ℝ] ℝ => L v) ((P.first (φ x)).comp_hasFDerivAt x h.hasFDerivAt).fderiv

theorem chain₂ (h : ContDiffAt ℝ 2 φ x) (v w : X) :
    fderiv ℝ (fun y => fderiv ℝ (P.f ∘ φ) y v) x w =
      P.d (φ x) * fderiv ℝ (fun y => fderiv ℝ φ y v) x w +
        P.dd (φ x) * fderiv ℝ φ x v * fderiv ℝ φ x w := by
  have hd := (P.second (φ x)).comp_hasFDerivAt x (h.differentiableAt (by norm_num)).hasFDerivAt
  have h₁ := (h.fderiv_right (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply
    (contDiffAt_const (c := v))
  have he : (fun y => fderiv ℝ (P.f ∘ φ) y v) =ᶠ[𝓝 x]
      (P.d ∘ φ) * (fun y => fderiv ℝ φ y v) := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    exact P.chain (hy.differentiableAt (by norm_num)) v
  rw [he.fderiv_eq,(hd.mul (h₁.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,Function.comp_apply,
    smul_eq_mul]
  ring

end Profile
end Curvature.Weighted.Elliptic
