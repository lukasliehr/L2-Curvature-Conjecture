import Curvature.Sequence.LogConvex

/-!
# Interpolation of offset sums

For `st:remainder-flux:initial-hierarchy` combine the two adjacent
inequalities before interpolating. To compare the interpolating
powers move a nonnegative amount of exponent from the smaller base
to the larger base. This also covers zero endpoint norms and gives
the smaller constant (j+1)3^(j²/16).
-/

open Filter Set
open scoped Real
noncomputable section

namespace Curvature.Sequence.InitialHierarchy

theorem add_adjacent {a b x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : a^2 ≤ √3 * x * X) (hb : b^2 ≤ √3 * y * Y) :
    (a+b)^2 ≤ √3 * (x+y) * (X+Y) := by
  have hc : 2*a*b ≤ √3 * (x*Y + y*X) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h := mul_le_mul ha hb (sq_nonneg _) (by positivity)
    nlinarith only [h,sq_nonneg (√3 * (x*Y - y*X))]
  nlinarith only [ha,hb,hc]

def L (j : ℕ) := (j+1:ℝ) * (3:ℝ) ^ ((j:ℝ)^2/16)
def Kint (m : ℕ) := (m+1:ℝ) * (3:ℝ) ^ ((m:ℝ)^2/4)

theorem one_le_L (j : ℕ) : 1 ≤ L j :=
  one_le_mul_of_one_le_of_one_le (by simp) (Real.one_le_rpow (by norm_num) (by positivity))

theorem L_mono : Monotone L := by
  intro i j hij
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  unfold L
  refine mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (by positivity) (by positivity)
  gcongr

theorem L_le_Kint (m : ℕ) : L m ≤ Kint m :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by nlinarith [sq_nonneg (m:ℝ)])) (by positivity)

private theorem move_power {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    x ^ (1-a) * y ^ a ≤ x ^ (1-b) * y ^ b := by
  have hd := sub_nonneg.mpr hab
  have hy := hx.trans hxy
  calc
    _ = x ^ (1-b) * x ^ (b-a) * y ^ a := by
      rw [← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hb) hd,
        show 1-b+(b-a) = 1-a by ring]
    _ ≤ x ^ (1-b) * y ^ (b-a) * y ^ a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx hxy hd) (Real.rpow_nonneg hx _)) (Real.rpow_nonneg hy _)
    _ = _ := by
      rw [mul_assoc,← Real.rpow_add_of_nonneg hy hd ha,sub_add_cancel]

def budget (ε : ℝ) (u : ℕ → ℝ) (i : ℕ) := ε + ∑ n ∈ Finset.range (i+1), u n

variable {u : ℕ → ℝ} {ε : ℝ} {i j m r a b : ℕ}
    (hε : 0 ≤ ε) (hu : ∀ i, 0 ≤ u i)
    (hadj : ∀ i, i+2 ≤ m → u (i+1)^2 ≤ √3 * u i * u (i+2))

include hu in
theorem budget_mono (ε : ℝ) : Monotone (budget ε u) := by
  intro i j hij
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hij)) (fun k _ _ => hu k))

include hu hε in
theorem le_budget (i : ℕ) : u i ≤ budget ε u i :=
  (Finset.single_le_sum (f := u) (fun k _ => hu k)
    (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (le_add_of_nonneg_left hε)

private theorem ratio_le (hj : 1 ≤ j) (hi : i ≤ j) : (i:ℝ)/j ≤ 1 :=
  (div_le_one (by exact_mod_cast hj : (0:ℝ) < j)).mpr (by exact_mod_cast hi)

include hu hadj in
theorem term_interpolation (hj : 1 ≤ j) (hm : j ≤ m) (hi : i ≤ j) :
    u i ≤ (3:ℝ) ^ ((j:ℝ)^2/16) * u 0 ^ (1-(i:ℝ)/j) * u j ^ ((i:ℝ)/j) := by
  have hc : 1 ≤ √3 := by norm_num
  have h := log_convex (a := u) hj hc (fun k _ => hu k)
    (fun k hk => hadj k (hk.trans hm)) hi
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (hu _) _)) (Real.rpow_nonneg (hu _) _))
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by nlinarith only [sq_nonneg ((j:ℝ)-2*i)])

include hu hε hadj

theorem interpolation (hj : 1 ≤ j) (hm : j ≤ m) (hr : r ≤ j) :
    budget ε u r ≤ L j * budget ε u 0 ^ (1-(r:ℝ)/j) * budget ε u j ^ ((r:ℝ)/j) := by
  let X := budget ε u 0
  let Y := budget ε u j
  let c := (3:ℝ) ^ ((j:ℝ)^2/16)
  let A := c * (X ^ (1-(r:ℝ)/j) * Y ^ ((r:ℝ)/j))
  have hx : 0 ≤ X := (hu _).trans (le_budget hε hu _)
  have he : X ≤ Y := budget_mono hu ε (Nat.zero_le _)
  have hy := hx.trans he
  have hc : 1 ≤ c := Real.one_le_rpow (by norm_num) (by positivity)
  have hb (i : ℕ) (hi : i ≤ r) :
      c * (X ^ (1-(i:ℝ)/j) * Y ^ ((i:ℝ)/j)) ≤ A :=
    mul_le_mul_of_nonneg_left (move_power hx he (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)) (ratio_le hj hr))
      (zero_le_one.trans hc)
  have h₀ : X ≤ A := by
    have h₀ := hb 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_div,sub_zero,Real.rpow_one,Real.rpow_zero,mul_one] at h₀
    exact (le_mul_of_one_le_left hx hc).trans h₀
  have hi (i : ℕ) (hi : i ∈ Finset.range r) : u (i+1) ≤ A := by
    have h₁ := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have h₂ := h₁.trans hr
    refine (term_interpolation hu hadj hj hm h₂).trans ?_
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow (hu _) (le_budget hε hu 0) (sub_nonneg.mpr (ratio_le hj h₂)))
      (Real.rpow_le_rpow (hu _) (le_budget hε hu j) (by positivity))
      (Real.rpow_nonneg (hu _) _) (Real.rpow_nonneg hx _)) (zero_le_one.trans hc)) (hb _ h₁)
  calc
    budget ε u r = X + ∑ i ∈ Finset.range r, u (i+1) := by
      unfold X budget
      rw [Finset.sum_range_one,Finset.sum_range_succ']
      ring
    _ ≤ A + ∑ _i ∈ Finset.range r, A := add_le_add h₀ (Finset.sum_le_sum hi)
    _ = (r+1:ℝ) * A := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
    _ ≤ (j+1:ℝ) * A := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_succ hr) (hx.trans h₀)
    _ = _ := by unfold L A X Y c; ring

theorem interpolation_coarse (hj : 1 ≤ j) (hm : j ≤ m) (hr : r ≤ j) :
    budget ε u r ≤ Kint m * budget ε u 0 ^ (1-(r:ℝ)/j) * budget ε u j ^ ((r:ℝ)/j) := by
  have hn (i : ℕ) := (hu i).trans (le_budget hε hu i)
  exact (interpolation hε hu hadj hj hm hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((L_mono hm).trans (L_le_Kint m)) (Real.rpow_nonneg (hn _) _)) (Real.rpow_nonneg (hn _) _))

theorem product (hm : a+b ≤ m) :
    budget ε u a * budget ε u b ≤ L m ^ 2 * budget ε u 0 * budget ε u (a+b) := by
  have hn (i : ℕ) := (hu i).trans (le_budget hε hu i)
  have hL : 1 ≤ L m ^ 2 := one_le_pow₀ (one_le_L m)
  by_cases hj : a+b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    rw [ha,hb,Nat.zero_add]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hn _) hL) (hn _)
  let j := a+b
  have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have hja : a ≤ j := Nat.le_add_right _ _
  have hjb : b ≤ j := Nat.le_add_left _ _
  have hh : (a:ℝ)/j + (b:ℝ)/j = 1 := by
    rw [← add_div,← Nat.cast_add]
    exact div_self (by exact_mod_cast hj)
  have hh' : 1-(a:ℝ)/j + (1-(b:ℝ)/j) = 1 := by linarith
  have ht := interpolation hε hu hadj hj' hm hja
  have hv := interpolation hε hu hadj hj' hm hjb
  refine (mul_le_mul ht hv (hn _) ((hn _).trans ht)).trans ?_
  calc
    _ = L j ^ 2 * (budget ε u 0 ^ (1-(a:ℝ)/j) * budget ε u 0 ^ (1-(b:ℝ)/j)) *
        (budget ε u j ^ ((a:ℝ)/j) * budget ε u j ^ ((b:ℝ)/j)) := by ring
    _ = L j ^ 2 * budget ε u 0 * budget ε u j := by
      rw [← Real.rpow_add_of_nonneg (hn 0) (sub_nonneg.mpr (ratio_le hj' hja))
        (sub_nonneg.mpr (ratio_le hj' hjb)),hh',Real.rpow_one,
        ← Real.rpow_add_of_nonneg (hn j) (by positivity) (by positivity),hh,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_L j)) (L_mono hm) _) (hn _)) (hn _)

end Curvature.Sequence.InitialHierarchy
