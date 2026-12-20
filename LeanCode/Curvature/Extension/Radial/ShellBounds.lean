import Curvature.Extension.Radial.ShellGeometry

/-! # Dyadic shell separation and comparison of the powers in the weighted estimates -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Radial

open Curvature.Extension.Classical (p p_pos p_continuous)

def gainWeight (e : ℕ) (x : X) := p x / p x ^ e

theorem gainWeight_pos (e : ℕ) (x : X) : 0 < gainWeight e x :=
  div_pos (p_pos x) (pow_pos (p_pos x) e)

theorem gainWeight_continuous (e : ℕ) : Continuous (gainWeight e) :=
  p_continuous.div (p_continuous.pow _) fun x => (pow_pos (p_pos x) e).ne'

theorem gainWeight_rpow {l d : ℕ} (h : l ≤ d) (x : X) :
    gainWeight (d - l) x = p x ^ (1 - (d : ℝ) + (l : ℝ)) := by
  rw [show 1 - (d : ℝ) + l = 1 - ((d - l : ℕ) : ℝ) by rw [Nat.cast_sub h]; ring,
    Real.rpow_sub (p_pos x), Real.rpow_one, Real.rpow_natCast]
  rfl

theorem gainWeight_bound {i : ℕ} {x : X} (hx : x ∈ shell i) (e : ℕ) :
    gainWeight e x ≤ 3 * shellScale i / shellScale i ^ e :=
  div_le_div₀ (by have := shellScale_pos i; positivity) (shell_p hx).2 (pow_pos (shellScale_pos i) e)
    (pow_le_pow_left₀ (shellScale_pos i).le (shell_p hx).1 e)

theorem piece_bounded (f : X → ℂ) (j : ℕ) :
    ∃ L : ℝ, ∀ᵐ y, L ≤ ‖y‖ → piece f j y = 0 := by
  refine ⟨2 * shellScale j, Eventually.of_forall fun y hy => ?_⟩
  exact indicator_of_notMem (fun h => hy.not_gt (shell_upper h)) _

theorem piece_mem {f : X → ℂ} {j : ℕ} {y : X} (h : piece f j y ≠ 0) : y ∈ shell j :=
  by_contra fun h' => h (indicator_of_notMem h' f)

variable {i j : ℕ}

theorem shellScale_le_of_near (h : Nat.dist i j ≤ 3) : shellScale i ≤ 8 * shellScale j := by
  have hij := shellScale_mono (show i ≤ j + 3 by unfold Nat.dist at h; omega)
  simpa only [shellScale, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num, mul_comm _ (8 : ℝ)]
    using hij

theorem shellScale_le_of_far (h : i+4 ≤ j) : 16 * shellScale i ≤ shellScale j := by
  have hij := shellScale_mono h
  simpa only [shellScale, pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num, mul_comm _ (16 : ℝ)]
    using hij

theorem shell_near (h : Nat.dist i j ≤ 3) {x y : X} (hx : x ∈ shell i) (hy : y ∈ shell j) :
    ‖x - y‖ < 20 * shellScale i := by
  have hji := shellScale_le_of_near (i := j) (j := i) (by rwa [Nat.dist_comm])
  linarith [norm_sub_le x y, shell_upper hx, shell_upper hy, shellScale_pos i]

theorem shell_far (h : 3 < Nat.dist i j) :
    ∃ U : Weighted.Region, shell i ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ shell j,
        3 * max (shellScale i) (shellScale j) / 4 ≤ ‖x-y‖ ∧
        ‖x-y‖ ≤ 3 * max (shellScale i) (shellScale j) := by
  unfold Nat.dist at h
  by_cases hij : i + 4 ≤ j
  · rw [max_eq_right (shellScale_mono (show i ≤ j by omega))]
    have hs := shellScale_le_of_far hij
    refine ⟨⟨ball 0 (shellScale j / 4), isOpen_ball⟩, fun x hx => mem_ball_zero_iff.mpr
      (by linarith [shell_upper hx, shellScale_pos i]), fun x hx y hy => ?_⟩
    have hx' := mem_ball_zero_iff.mp hx
    constructor
    · linarith [norm_sub_norm_le y x, norm_sub_rev y x, shell_lower (by omega) hy]
    · linarith [shell_upper hy, norm_sub_le x y, shellScale_pos j]
  · have hji : j + 4 ≤ i := by omega
    rw [max_eq_left (shellScale_mono (show j ≤ i by omega))]
    have hs := shellScale_le_of_far hji
    let V := {x : X | 7 * shellScale i / 8 < ‖x‖ ∧ ‖x‖ < 5 * shellScale i / 2}
    have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    refine ⟨⟨V, hV⟩, ?_, ?_⟩
    · intro x hx
      exact ⟨by linarith [shell_lower (by omega) hx, shellScale_pos i],
        by linarith [shell_upper hx, shellScale_pos i]⟩
    · intro x hx y hy
      rcases (show x ∈ V from hx) with ⟨hl,hu⟩
      constructor
      · linarith [norm_sub_norm_le x y, shell_upper hy]
      · linarith [shell_upper hy, norm_sub_le x y, shellScale_pos i]

theorem shellWeight_eq :
    shellWeight i j = Real.sqrt (shellScale i) * Real.sqrt (shellScale j) /
      max (shellScale i) (shellScale j) := by
  have h {m n : ℕ} (hmn : m ≤ n) :
      shellWeight m n = Real.sqrt (shellScale m) * Real.sqrt (shellScale n) /
        max (shellScale m) (shellScale n) := by
    rw [max_eq_right (shellScale_mono hmn), shellWeight, Nat.dist_eq_sub_of_le hmn,
      inv_pow, pow_sub₀ _ (by positivity) hmn]
    have hn := Real.sq_sqrt (shellScale_pos n).le
    have he (k : ℕ) : Real.sqrt (shellScale k) = Real.sqrt 2 ^ k := by
      rw [Real.sqrt_eq_iff_eq_sq (shellScale_pos k).le (by positivity), pow_right_comm,
        Real.sq_sqrt (by norm_num)]
      rfl
    rw [he n] at hn
    rw [he m, he n, ← div_eq_mul_inv, inv_div]
    have h₀ : 0 < Real.sqrt 2 := by positivity
    field_simp
    rw [hn, div_self (shellScale_pos n).ne']
  rcases le_total i j with hij | hij
  · exact h hij
  · rw [shellWeight_comm, max_comm, mul_comm]
    exact h hij

theorem shellWeight_near (h : Nat.dist i j ≤ 3) : 1 ≤ 4 * shellWeight i j := by
  have hh : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  have hs : (Real.sqrt 2)⁻¹ ^ 4 ≤ shellWeight i j :=
    pow_le_pow_of_le_one (by positivity) hh (by omega)
  rw [inv_pow, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)] at hs
  norm_num at hs
  linarith

theorem shell_near_bound {e : ℕ} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (h : Nat.dist i j ≤ 3) :
    (3 * shellScale i / shellScale i ^ e) * (C * shellScale i ^ e * (b / shellScale j)) ≤
      96 * C * shellWeight i j * b := by
  have hi := shellScale_pos i
  have hj := shellScale_pos j
  calc
    _ = 3 * C * (shellScale i / shellScale j) * b := by field_simp
    _ ≤ 3 * C * (32 * shellWeight i j) * b := by
      have hw : shellScale i / shellScale j ≤ 8 :=
        (div_le_iff₀ hj).mpr (shellScale_le_of_near h)
      gcongr
      linarith [shellWeight_near h]
    _ = _ := by ring

theorem shell_far_bound {e : ℕ} {A B C b : ℝ} (he : e ≤ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 ≤ b) :
    let R := shellScale i
    let S := shellScale j
    let M := max R S
    (3 * R / R ^ e) * ((C * (M ^ e / M ^ 3) * (B * Real.sqrt S * b)) *
        (A * R * Real.sqrt R)) ≤ 3 * A * B * C * shellWeight i j * b := by
  let R := shellScale i
  let S := shellScale j
  let M := max R S
  have hR : 0 < R := shellScale_pos i
  have hS : 0 < S := shellScale_pos j
  have hm : R ≤ M := le_max_left _ _
  have hM : 0 < M := hR.trans_le hm
  let D := 3 * A * B * C * (Real.sqrt R * Real.sqrt S / M) * b
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ = D * (R ^ (2-e) / M ^ (2-e)) := by
      rw [pow_sub₀ _ hR.ne' he, pow_sub₀ _ hM.ne' he]
      unfold D
      change 3 * R / R ^ e * ((C * (M ^ e / M ^ 3) * (B * Real.sqrt S * b)) *
        (A * R * Real.sqrt R)) = _
      field_simp
    _ ≤ D := mul_le_of_le_one_right hD ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ hR.le hm _))
    _ = _ := by rw [shellWeight_eq]

end Curvature.Extension.Radial
