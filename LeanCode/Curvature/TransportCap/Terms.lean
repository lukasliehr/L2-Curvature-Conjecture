import Curvature.TransportCap.Remainders

/-!
# The three terms of the expansion

Step 1 and the pointwise majorant of step 2 of Theorem `st:a17-transport-cap:decomposition`. A
derivative of the cut symbol is `|χ_ν| F₁ - d_ν F₂ + F₃`. At the centre the terms are bounded by
`|χ_ν|`, and their increments are bounded by the increments of `χ` and `d`, by `δ(|χ| + |d|)` and
by the excess. All constants are explicit.
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.TransportCap

section Real

variable {B κ ε δ C s P P' μ μ' q q' τ τ' d d' x y h : ℝ}

/-- The pointwise majorant for the increments of the terms. -/
def majorant (C ε δ d d' x h : ℝ) : ℝ :=
  h + |ε * (d - d')| + |δ * x| + |δ * d| + excess C ε h

theorem majorant_nonneg (hh : 0 ≤ h) : 0 ≤ majorant C ε δ d d' x h := by
  have := excess_nonneg C ε h
  unfold majorant
  positivity

/-- The increment of the first term. -/
theorem first_increment (hB : 1 ≤ B) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hs : s ∈ Icc (0:ℝ) 1) (hP' : |P'| ≤ B * κ) (hP : |P - P'| ≤ B * κ * (ε * δ))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : |x - y| ≤ h) :
    |-(s * P * remainder x y) - -(s * P' * remainder y y)| ≤
      4 * B ^ 2 * C * κ * majorant C ε δ d d' x h := by
  obtain ⟨-,r0,r1,r2,-,-⟩ := square_split hx hy
  have h0 : 0 ≤ h := (abs_nonneg _).trans hh
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hBκ : 0 ≤ B * κ := mul_nonneg hB0.le hκ
  have h1 : |P' * (remainder x y - y)| ≤ B * κ * (2 * h) := by
    rw [abs_mul]
    exact mul_le_mul hP' (r2.trans (by linarith)) (abs_nonneg _) hBκ
  have h2 : |(P - P') * remainder x y| ≤ B * κ * (2 * (δ * x)) := by
    rw [abs_mul,abs_of_nonneg r0]
    calc |P - P'| * remainder x y ≤ B * κ * (ε * δ) * (2 * x) :=
          mul_le_mul hP r1 r0 (by positivity)
      _ = B * κ * (2 * (ε * (δ * x))) := by ring
      _ ≤ _ := by
          have h3 : ε * (δ * x) ≤ δ * x := mul_le_of_le_one_left (by positivity) hε'
          gcongr
  have h3 : -(s * P * remainder x y) - -(s * P' * remainder y y) =
      -(s * (P' * (remainder x y - y) + (P - P') * remainder x y)) := by
    rw [(remainder_self hy).1]
    ring
  have h4 : h + δ * x ≤ majorant C ε δ d d' x h := by
    have h5 := excess_nonneg C ε h
    have h6 := le_abs_self (δ * x)
    unfold majorant
    linarith [abs_nonneg (ε * (d - d')),abs_nonneg (δ * d)]
  have h5 : 0 ≤ h + δ * x := by positivity
  rw [h3,abs_neg,abs_mul,abs_of_nonneg hs.1]
  calc s * |P' * (remainder x y - y) + (P - P') * remainder x y| ≤
        |P' * (remainder x y - y) + (P - P') * remainder x y| :=
        mul_le_of_le_one_left (abs_nonneg _) hs.2
    _ ≤ B * κ * (2 * h) + B * κ * (2 * (δ * x)) := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * (B * κ) * (h + δ * x) := by ring
    _ ≤ 4 * B ^ 2 * C * κ * (h + δ * x) := by
        refine mul_le_mul_of_nonneg_right ?_ h5
        have h7 : 1 ≤ B * C := one_le_mul_of_one_le_of_one_le hB hC
        nlinarith [mul_le_mul_of_nonneg_left h7 hBκ]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The increment of the second term. -/
theorem second_increment (hB : 1 ≤ B) (hκ : 0 ≤ κ) (hC : 1 ≤ C) (hs : s ∈ Icc (0:ℝ) 1)
    (hμ' : |μ'| ≤ B * κ) (hh : 0 ≤ h) (hτ : |τ - τ'| ≤ 2 * h) :
    |s * μ' * τ - s * μ' * τ'| ≤ 4 * B ^ 2 * C * κ * majorant C ε δ d d' x h := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hBκ : 0 ≤ B * κ := mul_nonneg hB0.le hκ
  have h4 : h ≤ majorant C ε δ d d' x h := by
    have h5 := excess_nonneg C ε h
    unfold majorant
    linarith [abs_nonneg (ε * (d - d')),abs_nonneg (δ * d),abs_nonneg (δ * x)]
  rw [show s * μ' * τ - s * μ' * τ' = s * (μ' * (τ - τ')) by ring,abs_mul,abs_of_nonneg hs.1]
  calc s * |μ' * (τ - τ')| ≤ |μ' * (τ - τ')| := mul_le_of_le_one_left (abs_nonneg _) hs.2
    _ ≤ B * κ * (2 * h) := by
        rw [abs_mul]
        exact mul_le_mul hμ' hτ (abs_nonneg _) hBκ
    _ = 2 * (B * κ) * h := by ring
    _ ≤ 4 * B ^ 2 * C * κ * h := by
        refine mul_le_mul_of_nonneg_right ?_ hh
        have h7 : 1 ≤ B * C := one_le_mul_of_one_le_of_one_le hB hC
        nlinarith [mul_le_mul_of_nonneg_left h7 hBκ]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The increment of the third term. -/
theorem third_increment (hB : 1 ≤ B) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hδ : 0 ≤ δ)
    (hC : 1 ≤ C) (hs : s ∈ Icc (0:ℝ) 1) (hP₁ : |P| ≤ B * κ) (hP' : |P'| ≤ B * κ)
    (hP : |P - P'| ≤ B * κ * (ε * δ)) (hμ' : |μ'| ≤ B * κ) (hμ : |μ - μ'| ≤ B * κ * (ε * δ))
    (hq₁ : |q| ≤ B) (hq' : |q'| ≤ B) (hq : |q - q'| ≤ B * δ) (hτ₁ : |τ| ≤ B * ε)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : |x - y| ≤ h) (hτx : |τ| ≤ 2 * x) (hτ : |τ - τ'| ≤ 2 * h) :
    |(q * P * τ - s * (μ * d - μ' * d') * τ - s * P * defect x y) -
      (q' * P' * τ' - s * (μ' * d' - μ' * d') * τ' - s * P' * defect y y)| ≤
        4 * B ^ 2 * C * κ * majorant C ε δ d d' x h := by
  obtain ⟨-,-,-,-,e0,e1⟩ := square_split hx hy
  have h0 : 0 ≤ h := (abs_nonneg _).trans hh
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hBκ : 0 ≤ B * κ := mul_nonneg hB0.le hκ
  have hx' : 0 ≤ δ * x := mul_nonneg hδ hx
  have hεδ : ε * δ ≤ δ := mul_le_of_le_one_left hδ hε'
  -- the factor `q P τ`
  have t1 : |q' * P' * (τ - τ')| ≤ B * (B * κ) * (2 * h) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hq' hP' (abs_nonneg _) hB0.le) hτ (abs_nonneg _) (by positivity)
  have t2 : |(q * (P - P') + (q - q') * P') * τ| ≤ 4 * (B * (B * κ)) * (δ * x) := by
    have h1 : |q * (P - P') + (q - q') * P'| ≤ 2 * (B * (B * κ)) * δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      calc |q| * |P - P'| + |q - q'| * |P'| ≤ B * (B * κ * (ε * δ)) + B * δ * (B * κ) :=
            add_le_add (mul_le_mul hq₁ hP (abs_nonneg _) hB0.le)
              (mul_le_mul hq hP' (abs_nonneg _) (by positivity))
        _ = B * (B * κ) * (ε * δ) + B * (B * κ) * δ := by ring
        _ ≤ B * (B * κ) * δ + B * (B * κ) * δ := by gcongr
        _ = _ := by ring
    rw [abs_mul]
    refine (mul_le_mul h1 hτx (abs_nonneg _) (by positivity)).trans_eq (by ring)
  -- the factor `m d τ`
  have t3 : |s * (μ * d - μ' * d') * τ| ≤ B * (B * κ) * (|ε * (d - d')| + |δ * d|) := by
    have h1 : |μ * d - μ' * d'| ≤ B * κ * (|d - d'| + ε * |δ * d|) := by
      rw [show μ * d - μ' * d' = μ' * (d - d') + (μ - μ') * d by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_mul δ d,abs_of_nonneg hδ]
      calc |μ'| * |d - d'| + |μ - μ'| * |d| ≤ B * κ * |d - d'| + B * κ * (ε * δ) * |d| := by
            gcongr
        _ = _ := by ring
    rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_mul ε,abs_of_nonneg hε]
    calc s * |μ * d - μ' * d'| * |τ| ≤ |μ * d - μ' * d'| * |τ| :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hs.2) (abs_nonneg _)
      _ ≤ B * κ * (|d - d'| + ε * |δ * d|) * (B * ε) :=
          mul_le_mul h1 hτ₁ (abs_nonneg _) (by positivity)
      _ = B * (B * κ) * (ε * |d - d'| + ε * (ε * |δ * d|)) := by ring
      _ ≤ _ := by
          have h2 : ε * (ε * |δ * d|) ≤ |δ * d| :=
            (mul_le_of_le_one_left (by positivity) hε').trans
              (mul_le_of_le_one_left (abs_nonneg _) hε')
          gcongr
  -- the square
  have t4 : |s * P * defect x y| ≤ B * κ * (C * (h + excess C ε h)) := by
    have h1 : defect x y ≤ C * (h + excess C ε h) := by
      have h2 : (x - y) ^ 2 ≤ h ^ 2 := by
        rw [← sq_abs (x - y)]
        exact pow_le_pow_left₀ (abs_nonneg _) hh 2
      have h3 := square_le_excess C ε h
      have h4 := excess_nonneg C ε h
      have h5 : C * ε * h ≤ C * h := by nlinarith [mul_nonneg (zero_le_one.trans hC) h0]
      nlinarith
    rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg e0]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hP₁) h1 e0 hBκ
  have hm : majorant C ε δ d d' x h =
      h + δ * x + (|ε * (d - d')| + |δ * d|) + excess C ε h := by
    rw [majorant,abs_of_nonneg hx']
    ring
  have hc1 : B * κ * C ≤ B ^ 2 * C * κ := by
    have h1 := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * κ * C by positivity)
    linarith
  have hc2 : B * (B * κ) ≤ B ^ 2 * C * κ := by
    have h1 := mul_le_mul_of_nonneg_right hC (show 0 ≤ B * (B * κ) by positivity)
    linarith
  have hn : 0 ≤ |ε * (d - d')| + |δ * d| := by positivity
  have hx0 := excess_nonneg C ε h
  have he : (q * P * τ - s * (μ * d - μ' * d') * τ - s * P * defect x y) -
      (q' * P' * τ' - s * (μ' * d' - μ' * d') * τ' - s * P' * defect y y) =
        q' * P' * (τ - τ') + (q * (P - P') + (q - q') * P') * τ -
          s * (μ * d - μ' * d') * τ - s * P * defect x y := by
    rw [(remainder_self hy).2]
    ring
  rw [he,hm]
  calc _ ≤ B * (B * κ) * (2 * h) + 4 * (B * (B * κ)) * (δ * x) +
        B * (B * κ) * (|ε * (d - d')| + |δ * d|) + B * κ * (C * (h + excess C ε h)) :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
    _ = 2 * (B * (B * κ)) * h + 4 * (B * (B * κ)) * (δ * x) +
        B * (B * κ) * (|ε * (d - d')| + |δ * d|) + B * κ * C * h +
          B * κ * C * excess C ε h := by ring
    _ ≤ 2 * (B ^ 2 * C * κ) * h + 4 * (B ^ 2 * C * κ) * (δ * x) +
        B ^ 2 * C * κ * (|ε * (d - d')| + |δ * d|) + B ^ 2 * C * κ * h +
          B ^ 2 * C * κ * excess C ε h := by gcongr
    _ ≤ _ := by
        have h1 : 0 ≤ B ^ 2 * C * κ := by positivity
        have h2 := mul_nonneg h1 h0
        have h3 := mul_nonneg h1 hn
        have h4 := mul_nonneg h1 hx0
        linarith

/-- The terms at the centre and the size of the first term. -/
theorem term_values (hB : 1 ≤ B) (hκ : 0 ≤ κ) (hC : 1 ≤ C) (hs : s ∈ Icc (0:ℝ) 1)
    (hP₁ : |P| ≤ B * κ) (hP' : |P'| ≤ B * κ) (hμ' : |μ'| ≤ B * κ) (hq' : |q'| ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hτ' : |τ'| ≤ 2 * y) :
    |-(s * P' * remainder y y)| ≤ 4 * B ^ 2 * C * κ * |y| ∧
      |s * μ' * τ'| ≤ 4 * B ^ 2 * C * κ * |y| ∧
      |q' * P' * τ' - s * (μ' * d' - μ' * d') * τ' - s * P' * defect y y| ≤
        4 * B ^ 2 * C * κ * |y| ∧
      |-(s * P * remainder x y)| ≤ 4 * B ^ 2 * C * κ * |x| := by
  obtain ⟨-,r0,r1,-,-,-⟩ := square_split hx hy
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hBκ : 0 ≤ B * κ := mul_nonneg hB0.le hκ
  have h7 : 1 ≤ B * C := one_le_mul_of_one_le_of_one_le hB hC
  have hc1 : 2 * (B * κ) ≤ 4 * B ^ 2 * C * κ := by
    nlinarith [mul_le_mul_of_nonneg_left h7 hBκ]
  have hc2 : 2 * (B * (B * κ)) ≤ 4 * B ^ 2 * C * κ := by
    nlinarith [mul_le_mul_of_nonneg_right hC (show 0 ≤ B * (B * κ) by positivity)]
  have hcut {a z w : ℝ} (ha : |a| ≤ B * κ) (hz : |z| ≤ 2 * w) (hw : 0 ≤ w) :
      |s * a * z| ≤ 4 * B ^ 2 * C * κ * |w| := by
    rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg hw]
    calc s * |a| * |z| ≤ B * κ * (2 * w) :=
          mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ha) hz (abs_nonneg _) hBκ
      _ = 2 * (B * κ) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc1 hw
  rw [abs_neg,abs_neg,(remainder_self hy).1,(remainder_self hy).2]
  refine ⟨hcut hP' (by rw [abs_of_nonneg hy]; linarith) hy,hcut hμ' hτ' hy,?_,
    hcut hP₁ (by rwa [abs_of_nonneg r0]) hx⟩
  rw [show q' * P' * τ' - s * (μ' * d' - μ' * d') * τ' - s * P' * 0 = q' * P' * τ' by ring,
    abs_mul,abs_mul,abs_of_nonneg hy]
  calc |q'| * |P'| * |τ'| ≤ B * (B * κ) * (2 * y) :=
        mul_le_mul (mul_le_mul hq' hP' (abs_nonneg _) hB0.le) hτ' (abs_nonneg _) (by positivity)
    _ = 2 * (B * (B * κ)) * y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc2 hy

/-- The expansion of a derivative of the cut symbol. -/
theorem term_sum (hx : 0 ≤ x) (hy : 0 ≤ y) :
    q * P * τ - s * P * x ^ 2 - s * μ * d * τ = y * -(s * P * remainder x y) +
      -(d' * (s * μ' * τ)) + (q * P * τ - s * (μ * d - μ' * d') * τ - s * P * defect x y) := by
  rw [(square_split hx hy).1]
  ring

end Real

end Curvature.TransportCap
