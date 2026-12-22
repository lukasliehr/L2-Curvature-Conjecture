import Curvature.Optical.AngularGeometry.TensorLength
import Curvature.Optical.AngularGeometry.Forms

/-!
# Lengths of sums, products and insertions in a finite family

Elementary consequences of `st:fd114-1:contractions` for covectors and bilinear forms, used in the
estimates of the angular equations.
-/

open Finset
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type*} [Fintype κ]
    {e : κ → V} {r : ℕ}

theorem frameLength_eval {F H : V [×r]→L[ℝ] ℝ} (h : ∀ a : Fin r → κ, F (e ∘ a) = H (e ∘ a)) :
    frameLength e F = frameLength e H := by
  rw [frameLength_eq,frameLength_eq]
  exact congrArg _ (sum_congr rfl fun a _ => by rw [h a])

theorem frameLength_smul (c : ℝ) (F : V [×r]→L[ℝ] ℝ) :
    frameLength e (c • F) = |c| * frameLength e F := by
  have h : array e (c • F) = c • array e F := by
    ext a
    simp [array]
  rw [frameLength,h,norm_smul,Real.norm_eq_abs]
  rfl

theorem frameLength_add (F G : V [×r]→L[ℝ] ℝ) :
    frameLength e (F + G) ≤ frameLength e F + frameLength e G := by
  have h : array e (F + G) = array e F + array e G := by
    ext a
    simp [array]
  rw [frameLength,h]
  exact norm_add_le _ _

theorem frameLength_neg (F : V [×r]→L[ℝ] ℝ) : frameLength e (-F) = frameLength e F := by
  rw [← neg_one_smul ℝ F,frameLength_smul,abs_neg,abs_one,one_mul]

/-- The length after insertion of a vector with components `w` in the first slot. -/
theorem frameLength_insert {T : V [×r]→L[ℝ] ℝ} {F : V [×(r+1)]→L[ℝ] ℝ} {w : κ → ℝ}
    (h : ∀ x : Fin r → κ, T (e ∘ x) =
      ∑ c, w c * F ((0 : Fin (r+1)).insertNth (e c) (e ∘ x) : Fin (r+1) → V)) :
    frameLength e T ≤ rowLength w * frameLength e F := by
  refine (pow_le_pow_iff_left₀ (frameLength_nonneg e _)
    (mul_nonneg (rowLength_nonneg _) (frameLength_nonneg e _)) two_ne_zero).mp ?_
  rw [mul_pow,rowLength_sq,frameLength_sq,frameLength_slot e 0,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [h]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

/-- Cauchy's inequality for a covector. -/
theorem covector_le (a : V →L[ℝ] ℝ) (w : κ → ℝ) :
    |a (∑ c, w c • e c)| ≤ rowLength w * frameLength e (one a) := by
  have h : frameLength e (one a) = rowLength fun c => a (e c) := by
    rw [frameLength_eq]
    exact congrArg _ ((Equiv.funUnique (Fin 1) κ).sum_comp fun c => a (e c) ^ 2)
  rw [h,← Real.sqrt_sq_eq_abs,rowLength,rowLength,← Real.sqrt_mul (sum_nonneg fun _ _ =>
    sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  simp only [map_sum,map_smul,smul_eq_mul]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

/-- The length of a product of two forms. -/
theorem frameLength_mul {S C T : Form V}
    (h : ∀ a c, T (e a) (e c) = ∑ d, S (e a) (e d) * C (e d) (e c)) :
    frameLength e (two T) ≤ frameLength e (two S) * frameLength e (two C) := by
  refine le_trans (le_of_eq ?_) (frameLength_cross e 1 0 (two S) (two C))
  refine frameLength_eval (r := 2) fun m => ?_
  rw [two_apply]
  refine (h _ _).trans ?_
  rw [frameCross,_root_.sum_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [tprod_apply,curry_apply,curry_apply,two_apply,two_apply]
  rfl

/-- The length of a product of a form and a covector. -/
theorem frameLength_mulV {S : Form V} {a t : V →L[ℝ] ℝ}
    (h : ∀ x, t (e x) = ∑ d, S (e x) (e d) * a (e d)) :
    frameLength e (one t) ≤ frameLength e (two S) * frameLength e (one a) := by
  refine le_trans (le_of_eq ?_) (frameLength_cross e 1 0 (two S) (one a))
  refine frameLength_eval (r := 1) fun m => ?_
  rw [one_apply]
  refine (h _).trans ?_
  rw [frameCross,_root_.sum_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [tprod_apply,curry_apply,curry_apply,two_apply,one_apply]
  rfl

/-- Insertion of a vector in the first slot of a form. -/
theorem frameLength_row {S : Form V} {t : V →L[ℝ] ℝ} {w : κ → ℝ}
    (h : ∀ x, t (e x) = ∑ c, w c * S (e c) (e x)) :
    frameLength e (one t) ≤ rowLength w * frameLength e (two S) := by
  refine frameLength_insert fun x => ?_
  rw [one_apply]
  refine (h _).trans (sum_congr rfl fun c _ => ?_)
  rw [two_apply]
  rfl

/-- Two estimates with a common factor give an estimate of the square sum. -/
theorem pair_bound {a b c z s u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : a ≤ s * c + u) (h₂ : b ≤ s * z + v) :
    √(a^2+b^2) ≤ s * √(c^2+z^2) + u + v := by
  set y := √(c^2+z^2) with hy
  have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
  have hy₂ : y^2 = c^2+z^2 := Real.sq_sqrt (by positivity)
  have hcy : c ≤ y := Real.le_sqrt_of_sq_le (by nlinarith)
  have hzy : z ≤ y := Real.le_sqrt_of_sq_le (by nlinarith)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have e₁ : a^2 ≤ (s*c+u)^2 := pow_le_pow_left₀ ha h₁ 2
  have e₂ : b^2 ≤ (s*z+v)^2 := pow_le_pow_left₀ hb h₂ 2
  have e₃ : s*(c*u) ≤ s*(y*u) := by gcongr
  have e₄ : s*(z*v) ≤ s*(y*v) := by gcongr
  have e₅ : (s*y+u+v)^2 - (s*c+u)^2 - (s*z+v)^2 = s^2*(y^2-(c^2+z^2)) +
      2*(s*(y*u)-s*(c*u)) + 2*(s*(y*v)-s*(z*v)) + 2*(u*v) := by ring
  have e₆ : 0 ≤ u*v := mul_nonneg hu hv
  rw [hy₂,sub_self,mul_zero,zero_add] at e₅
  linarith

end Curvature.Optical.AngularGeometry
