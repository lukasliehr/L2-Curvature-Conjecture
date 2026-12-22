import Curvature.Heat.Matrices.Weights
import Curvature.Heat.Resolutions.Symbols

/-!
# Heat symbols on the spectral windows

Lemma 22.25 (`st:heat-b:matrices`). The upper bound uses one
vanishing moment above the spectral index and exponential decay
below it. The finite sum in the reverse estimate retains the low
block exactly when the window of indices reaches zero.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Heat

namespace Bands

variable {a : ℝ} {k : ℕ}

theorem window_nonneg (ha : a ∈ window k) : 0 ≤ a := by
  refine le_trans ?_ ha.1
  split <;> positivity

theorem window_upper (ha : a ∈ window k) (s : ℤ) :
    4^s * a ≤ 4^(s+k+2) := by
  refine (mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ (4:ℝ)^s)).trans_eq ?_
  rw [add_assoc,zpow_add₀ (by norm_num : (4:ℝ) ≠ 0)]
  norm_cast

theorem window_lower (ha : a ∈ window k) (hk : 0 < k) (s : ℤ) :
    4^(s+k-2) ≤ 4^s * a := by
  have hh : (4:ℝ)^k / 16 ≤ a := by simpa only [if_neg hk.ne'] using ha.1
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4:ℝ)^s))
  rw [zpow_sub₀ (by norm_num : (4:ℝ) ≠ 0),zpow_add₀ (by norm_num : (4:ℝ) ≠ 0),
    zpow_natCast,mul_div_assoc]
  norm_num

theorem window_nonempty (k : ℕ) : (window k).Nonempty := by
  refine ⟨(4:ℝ)^k,?_,pow_le_pow_right₀ (by norm_num) (by omega)⟩
  split
  · positivity
  exact div_le_self (by positivity) (by norm_num)

end Bands

namespace Profiles

open Profile (mass low)
open Bands (window window_upper window_lower window_nonneg)

variable (p : Profiles) {a : ℝ} {j k : ℕ}

theorem h_exp (j : ℕ) (ha : 0 ≤ a) :
    |Symbol.val (p.h j) a| ≤ 2 * mass p.n * Real.exp (-(4^(1-(j:ℤ))*a)) := by
  by_cases hj : j = 0
  · subst j
    rw [p.h_zero_val ha,Nat.cast_zero,sub_zero,zpow_one]
    exact (Profile.low_exp p.moments (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (Profile.mass_nonneg _) (by norm_num)) (Real.exp_pos _).le)
  rw [p.h_val (Nat.pos_of_ne_zero hj) ha]
  exact Profile.high_exp p.moments (by positivity)

theorem h_window (j : ℕ) (ha : a ∈ window k) :
    |Symbol.val (p.h j) a| ≤ p.M j k := by
  have ha₀ := window_nonneg ha
  have hm := Profile.mass_nonneg p.n
  rw [p.M_eq,B]
  rcases le_or_gt k j with hj|hj
  · rw [abs_of_nonneg (by omega : 0 ≤ (j:ℤ)-k)]
    by_cases hz : j = 0
    · have hk : k = 0 := by omega
      subst j k
      rw [p.h_zero_val ha₀,sub_self,neg_zero,zpow_zero,mul_one]
      refine (Profile.low_exp p.moments (by positivity)).trans ?_
      exact (mul_le_of_le_one_right hm (Real.exp_le_one_iff.mpr (by linarith))).trans
        (le_mul_of_one_le_left hm (by norm_num))
    rw [p.h_val (Nat.pos_of_ne_zero hz) ha₀]
    refine (Profile.high_linear p.moments (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (window_upper ha (1-(j:ℤ))) (by positivity)).trans_eq ?_)
    rw [show 1-(j:ℤ)+k+2 = 3 + -((j:ℤ)-k) by omega,
      zpow_add₀ (by norm_num : (4:ℝ) ≠ 0)]
    norm_num
    ring
  · rw [abs_of_nonpos (by omega : (j:ℤ)-k ≤ 0),neg_neg]
    have hl := window_lower ha (by omega) (1-(j:ℤ))
    have hd : Real.exp (-(4^(1-(j:ℤ))*a)) ≤ 4 * (4:ℝ)^((j:ℤ)-k) := by
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) (hl.trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))).trans_eq ?_
      rw [← zpow_neg,show -(1-(j:ℤ)+k-2) = 1 + ((j:ℤ)-k) by omega,
        zpow_add₀ (by norm_num : (4:ℝ) ≠ 0),zpow_one]
    refine (p.h_exp j ha₀).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem h_window_sup (j k : ℕ) :
    (⨆ a : window k, |Symbol.val (p.h j) a.val|) ≤ p.M j k := by
  letI : Nonempty (window k) := (Bands.window_nonempty k).to_subtype
  exact ciSup_le fun a => p.h_window j a.property

def blockSum (k : ℕ) : Symbol := ∑ j ∈ p.I k, p.h j

theorem block_value (k : ℕ) (ha : 0 ≤ a) :
    Symbol.val (p.blockSum k) a =
      low p.n (4^(1-(k:ℤ)-p.L)*a) -
        if k ≤ p.L then 0 else low p.n (4^(2-(k:ℤ)+p.L)*a) := by
  have hi : p.I k = Finset.Ico (k-p.L) (k+p.L+1) := by
    ext j
    simp only [I,Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [blockSum,Symbol.val_sum,hi,Finset.sum_Ico_eq_sub _ (by omega),p.sum_val _ ha,
    Nat.cast_add,← sub_sub]
  by_cases h : k ≤ p.L
  · rw [if_pos h,Nat.sub_eq_zero_of_le h,Finset.range_zero,Finset.sum_empty]
  rw [if_neg h,show k-p.L = (k-p.L-1)+1 by omega,p.sum_val _ ha,
    show 1 - ((k - p.L - 1 : ℕ):ℤ) = 2-(k:ℤ)+p.L by omega]

theorem block_lower (ha : a ∈ window k) : 1/2 ≤ Symbol.val (p.blockSum k) a := by
  have ha₀ := window_nonneg ha
  have hm := Profile.mass_nonneg p.n
  have hu := window_upper ha (1-(k:ℤ)-p.L)
  rw [show 1-(k:ℤ)-p.L+k+2 = 3-(p.L:ℤ) by omega] at hu
  have hh := (abs_le.mp ((Profile.low_difference p.moments (by positivity)).trans
    (mul_le_mul_of_nonneg_left hu (by positivity)))).1
  rw [p.block_value _ ha₀]
  by_cases hk : k ≤ p.L
  · rw [if_pos hk]
    linarith only [hh,p.L_spec.2,mul_nonneg hm (Real.exp_pos (-(4^p.L))).le]
  rw [if_neg hk]
  have hl := window_lower ha (by omega) (2-(k:ℤ)+p.L)
  rw [show 2-(k:ℤ)+p.L+k-2 = (p.L:ℤ) by omega,zpow_natCast] at hl
  have he := (le_abs_self _).trans ((Profile.low_exp p.moments (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hl)) hm))
  linarith only [hh,p.L_spec.2,he]

end Profiles
end Curvature.Heat
