import Curvature.Initial.ScalarSigns.Input
import Mathlib.MeasureTheory.Group.Integral

/-!
# The two signs of scalar assembly

Lemma `st:scalar-assembly:signs`. Reflect the Cartesian frequency
variable inside each absolutely convergent spatial section. The
origin contributes zero for either sign, independently of the
angular convention there. The output comparison holds for extended
norms before any L² estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate
noncomputable section

namespace Curvature.Initial.ScalarSigns
open Angular (Sphere Space)
open ScalarAssembly (Phase extended Symbol)
open Bounds (D Bounded kernel)
open Inversion (Seed Amplitude p)
open Differentiate (unit unit_apply normalization)
open Optical.NormalData (plus minus)
open Parabolic.Graph (Field)

theorem unit_neg {ξ : Space} (h : ξ ≠ 0) : unit (-ξ) = -unit ξ := by
  apply Subtype.ext
  change (unit (-ξ)).val = -(unit ξ).val
  rw [unit_apply (neg_ne_zero.mpr h),unit_apply h,norm_neg,smul_neg]

variable {g : Field} {u : Seed} {R₀ : ℝ} {a b : Amplitude}

theorem kernel_reflect (u : Seed) {c : ℂ} (h : ∀ x w, conj (a (x,-w)) = c * b (x,w))
    (f : D) (x : Space) :
    (fun ξ => conj (kernel (p u minus) a f.val x (-ξ))) =ᵐ[volume]
      (fun ξ => c * kernel (p u plus) b (reflect f).val x ξ) := by
  filter_upwards [reflect_ae f] with ξ hξ
  by_cases hz : ξ = 0
  · simp [kernel,hz]
  simp only [kernel,if_neg hz,if_neg (neg_ne_zero.mpr hz),norm_neg,unit_neg hz,p,
    Optical.NormalData.signed_minus,Optical.NormalData.signed_plus,neg_neg,hξ,
    smul_eq_mul,map_mul,h,← Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,map_neg,neg_mul,mul_neg]
  ring

theorem operator (A : Phase g u R₀) (ha : Bounded a) (hb : Bounded b) {c : ℂ}
    (h : ∀ x w, conj (a (x,-w)) = c * b (x,w)) (f : D) (x : Space) :
    conj (A.T minus ha f x) = c * A.T plus hb (reflect f) x := by
  change conj (normalization • ∫ ξ, kernel (p u minus) a f.val x ξ) =
    c * (normalization • ∫ ξ, kernel (p u plus) b (reflect f).val x ξ)
  rw [Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,
    ← integral_conj,← integral_neg_eq_self,mul_left_comm c,← integral_const_mul c]
  exact congrArg ((normalization:ℂ) * ·) (integral_congr_ae (kernel_reflect u h f x))

theorem symbol (A : Phase g u R₀) {b₁ b₂ : Space × Sphere → ℝ}
    (h₁ : Bounded fun z => (b₁ z : ℂ)) (h₂ : Bounded fun z => (b₂ z : ℂ))
    {s : ℝ} (h : ∀ x w, b₁ (x,-w) = s * b₂ (x,w)) (f : D) (x : Space) :
    conj (A.T minus h₁ f x) = (s:ℂ) * A.T plus h₂ (reflect f) x :=
  operator A h₁ h₂ (fun x w => by rw [Complex.conj_ofReal,h,Complex.ofReal_mul]) f x

theorem symbol_norm_eq (A : Phase g u R₀) {b₁ b₂ : Space × Sphere → ℝ}
    (h₁ : Bounded fun z => (b₁ z : ℂ)) (h₂ : Bounded fun z => (b₂ z : ℂ))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (h : ∀ x w, b₁ (x,-w) = s * b₂ (x,w)) (f : D) :
    extended (A.T minus h₁ f) = extended (A.T plus h₂ (reflect f)) := by
  apply eLpNorm_congr_norm_ae
  refine .of_forall fun x => ?_
  rw [← Complex.norm_conj (A.T minus h₁ f x),symbol A h₁ h₂ h,norm_mul]
  rcases hs with rfl|rfl <;> simp

theorem conjugation (A : Phase g u R₀) (f : D) (x : Space) :
    conj (A.M minus f x) = A.M plus (reflect f) x := by
  simpa only [Phase.M,one_mul] using operator A Symbol.one.bounded Symbol.one.bounded
    (c := 1) (fun _ _ => by simp [Symbol.one]) f x

theorem norm_eq (A : Phase g u R₀) (f : D) :
    extended (A.M minus f) = extended (A.M plus (reflect f)) := by
  apply eLpNorm_congr_norm_ae
  exact .of_forall fun x => by rw [← conjugation,Complex.norm_conj]

end Curvature.Initial.ScalarSigns
