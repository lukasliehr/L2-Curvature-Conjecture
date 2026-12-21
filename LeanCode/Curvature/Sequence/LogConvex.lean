import Curvature.Sequence.Holder.Powers

/-!
# A finite system of adjacent inequalities

Lemma 8.8 (`st:sequence:log-convex`). All indexing is restricted
to the indicated finite interval. Propagate positivity from a
positive interior entry before taking logarithms. The discrete
supporting line uses the forward difference at that entry.
-/

open Set
open scoped Real

namespace Curvature.Sequence

variable {m j : ℕ} {c : ℝ} {a : ℕ → ℝ}

private theorem discrete_chord (b : ℕ → ℝ) (hj : j < m)
    (h : ∀ i, i+2 ≤ m → 2 * b (i+1) ≤ b i + b (i+2)) :
    b j ≤ (1-(j:ℝ)/m) * b 0 + ((j:ℝ)/m) * b m := by
  let d := fun i => b (i+1) - b i
  have hd {i k : ℕ} (hik : i ≤ k) (hk : k < m) : d i ≤ d k := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k h' ih =>
      refine (ih (by omega)).trans ?_
      unfold d
      linarith [h k (by omega)]
  have left (i : ℕ) (hi : i ≤ j) : b i - b 0 ≤ i * d j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have H : b (i+1) - b i ≤ d j := hd (by omega : i ≤ j) hj
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have right (i : ℕ) (hi : j ≤ i) (hi' : i ≤ m) :
      ((i:ℝ)-j)*d j ≤ b i - b j := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i h' ih =>
      have H : d j ≤ b (i+1) - b i := hd h' (by omega)
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : (j:ℝ) ≤ m := by exact_mod_cast hj.le
  have h₁ := mul_le_mul_of_nonneg_left (left j le_rfl) (sub_nonneg.mpr he)
  have h₂ := mul_le_mul_of_nonneg_left (right m hj.le le_rfl) (Nat.cast_nonneg (α := ℝ) j)
  field_simp
  linarith only [h₁,h₂]

private theorem positive_all (hn : ∀ i ≤ m, 0 ≤ a i)
    (hadj : ∀ i, i+2 ≤ m → a (i+1)^2 ≤ c * a i * a (i+2))
    (h₀ : 0 < j) (hj : j < m) (ha : 0 < a j) : ∀ i ≤ m, 0 < a i := by
  have next (i : ℕ) (hi : i+2 ≤ m) (hp : 0 < a (i+1)) :
      0 < a i ∧ 0 < a (i+2) := by
    have H := (sq_pos_of_pos hp).trans_le (hadj i hi)
    constructor
    · exact lt_of_le_of_ne (hn i (by omega)) fun he => by simp [← he] at H
    · exact lt_of_le_of_ne (hn _ hi) fun he => by simp [← he] at H
  intro i hi
  rcases le_total i j with h|h
  · exact Nat.decreasingInduction (motive := fun k _ => 0 < a k)
      (fun k hk hp => (next k (by omega) hp).1) ha h
  · induction i, h using Nat.le_induction with
    | base => exact ha
    | succ i h' ih =>
      cases i with
      | zero => omega
      | succ i => exact (next i hi (ih (by omega))).2

theorem log_convex (hm : 1 ≤ m) (hc : 1 ≤ c) (hn : ∀ i ≤ m, 0 ≤ a i)
    (hadj : ∀ i, i+2 ≤ m → a (i+1)^2 ≤ c * a i * a (i+2)) (hj : j ≤ m) :
    a j ≤ c ^ ((j:ℝ)*(m-j)/2) * a 0 ^ (1-(j:ℝ)/m) * a m ^ ((j:ℝ)/m) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc' : 0 < c := zero_lt_one.trans_le hc
  by_cases h₀ : j = 0
  · subst j
    simp
  rcases hj.eq_or_lt with rfl|hj
  · simp [div_self hm'.ne']
  rcases (hn _ hj.le).eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (hn 0 (by omega)) _)) (Real.rpow_nonneg (hn _ le_rfl) _)
  have hp := positive_all hn hadj (Nat.pos_of_ne_zero h₀) hj h
  let b := fun i : ℕ => Real.log (a i) - ((i:ℝ)*(m-i)/2)*Real.log c
  have hb (i : ℕ) (hi : i+2 ≤ m) : 2 * b (i+1) ≤ b i + b (i+2) := by
    have ht := hp i (by omega)
    have hu := hp (i+2) hi
    have hv := hp (i+1) (by omega)
    have he := Real.log_le_log (sq_pos_of_pos hv) (hadj i hi)
    rw [Real.log_pow,Real.log_mul (mul_pos hc' ht).ne' hu.ne',
      Real.log_mul hc'.ne' ht.ne',Nat.cast_ofNat] at he
    unfold b
    push_cast
    linarith
  have hl := hp 0 (by omega)
  have hr := hp m le_rfl
  have H := discrete_chord b hj hb
  simp only [b,Nat.cast_zero,zero_mul,zero_div,sub_self,mul_zero,sub_zero] at H
  apply (Real.log_le_log_iff h (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hc',Real.log_rpow hl,Real.log_rpow hr]
  linarith

end Curvature.Sequence
