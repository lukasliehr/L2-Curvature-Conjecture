import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Positive gaps for bounded complex forms

Part one of `fio:gap`. The first variable is complex linear and the second
is conjugate linear. The operator norm of the curried form takes the
supremum on the two unit balls, including zero-dimensional spaces.
-/

open Set
open scoped ComplexConjugate
noncomputable section

namespace Curvature.FIO.Gap

abbrev Form (X : Type*) (Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] := X →L[ℂ] Y →L⋆[ℂ] ℂ

variable {X : Type*} {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {a b A B d : ℝ} {U : X →L[ℂ] X} {V : Y →L[ℂ] Y} {H : Form X Y}

def L (U : X →L[ℂ] X) (V : Y →L[ℂ] Y) (H : Form X Y) : Form X Y :=
  H.comp U + (H.flip.comp V).flip

theorem L_apply (U : X →L[ℂ] X) (V : Y →L[ℂ] Y) (H : Form X Y) (x : X) (y : Y) :
    L U V H x y = H (U x) y + H x (V y) := rfl

theorem L_twice (U : X →L[ℂ] X) (V : Y →L[ℂ] Y) (H : Form X Y) (x : X) (y : Y) :
    L U V (L U V H) x y =
      H (U (U x)) y + 2 * H (U x) (V y) + H x (V (V y)) := by
  simp only [L_apply]
  ring

theorem real_left (H : Form X Y) (r : ℝ) (x : X) (y : Y) :
    H ((r:ℂ) • x) y = r * H x y := by
  rw [map_smul,smul_apply,smul_eq_mul]

theorem real_right (H : Form X Y) (r : ℝ) (x : X) (y : Y) :
    H x ((r:ℂ) • y) = r * H x y := by
  rw [map_smulₛₗ,smul_eq_mul]
  simp

theorem first_norm (ha : 0 < a) (haA : a ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (hu : ‖(A:ℂ) • ContinuousLinearMap.id ℂ X - U‖ ≤ A-a)
    (hv : ‖(B:ℂ) • ContinuousLinearMap.id ℂ Y - V‖ ≤ B-b)
    (hd : 0 ≤ d) (h : ∀ x y, ‖H (U x) y + H x (V y)‖ ≤ d * ‖x‖ * ‖y‖) :
    ‖H‖ ≤ d / (a+b) := by
  have hp : 0 < A+B := by linarith
  let C := d + ‖H‖ * (A-a) + ‖H‖ * (B-b)
  have hc : 0 ≤ C := by
    have := sub_nonneg.mpr haA
    have := sub_nonneg.mpr hbB
    unfold C
    positivity
  have hh : ‖H‖ ≤ C / (A+B) := by
    refine H.opNorm_le_bound₂ (by positivity) fun x y => ?_
    have he : ((A+B:ℝ):ℂ) * H x y =
        H (U x) y + H x (V y) + H ((A:ℂ) • x - U x) y + H x ((B:ℂ) • y - V y) := by
      rw [map_sub,sub_apply,map_sub,real_left,real_right,Complex.ofReal_add]
      ring
    have h₁ : ‖(A:ℂ) • x - U x‖ ≤ (A-a) * ‖x‖ :=
      ((A:ℂ) • ContinuousLinearMap.id ℂ X - U).le_of_opNorm_le hu x
    have h₂ : ‖(B:ℂ) • y - V y‖ ≤ (B-b) * ‖y‖ :=
      ((B:ℂ) • ContinuousLinearMap.id ℂ Y - V).le_of_opNorm_le hv y
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm,
      ← Real.norm_of_nonneg hp.le,← Complex.norm_real,← norm_mul,he]
    refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
      (add_le_add (h x y) (H.le_of_opNorm₂_le_of_le le_rfl h₁ le_rfl)))
      (H.le_of_opNorm₂_le_of_le le_rfl le_rfl h₂)).trans_eq ?_)
    unfold C
    ring
  rw [le_div_iff₀ hp] at hh
  rw [le_div_iff₀ (add_pos ha hb)]
  unfold C at hh
  linarith only [hh]

theorem first (ha : 0 < a) (haA : a ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (hu : ‖(A:ℂ) • ContinuousLinearMap.id ℂ X - U‖ ≤ A-a)
    (hv : ‖(B:ℂ) • ContinuousLinearMap.id ℂ Y - V‖ ≤ B-b)
    (hd : 0 ≤ d) (h : ∀ x y, ‖H (U x) y + H x (V y)‖ ≤ d * ‖x‖ * ‖y‖)
    (x : X) (y : Y) : ‖H x y‖ ≤ d * ‖x‖ * ‖y‖ / (a+b) := by
  rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div]
  exact H.le_of_opNorm₂_le_of_le (first_norm ha haA hb hbB hu hv hd h) le_rfl le_rfl

end Curvature.FIO.Gap
