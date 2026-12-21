import Curvature.Heat.Bands.Support

/-!
# The same cutoff on the Euclidean Fourier side

These identities use the original planar function, with squared
frequency as spectral variable. All powers with a shifted index are
also recorded in the integer exponent convention.
-/

open Filter Set
open scoped Topology Real
noncomputable section

namespace Curvature.Heat.Bands

theorem core_int {j : ℕ} (hj : 0 < j) :
    core j = Icc ((4:ℝ) ^ ((j:ℤ)-1)) (4 ^ ((j:ℤ)+1)) := by
  simp only [core,if_neg hj.ne',pow_succ,zpow_add₀ (by norm_num : (4:ℝ) ≠ 0),
    zpow_sub₀ (by norm_num : (4:ℝ) ≠ 0),zpow_natCast,zpow_one]

theorem window_int {j : ℕ} (hj : 0 < j) :
    window j = Icc ((4:ℝ) ^ ((j:ℤ)-2)) (4 ^ ((j:ℤ)+2)) := by
  simp only [window,if_neg hj.ne',pow_add,zpow_add₀ (by norm_num : (4:ℝ) ≠ 0),
    zpow_sub₀ (by norm_num : (4:ℝ) ≠ 0),zpow_natCast]
  norm_num

namespace Cutoff
variable (C : Cutoff)

theorem ψ_int {j : ℕ} (hj : 0 < j) (a : ℝ) :
    C.ψ j a = C.χ (2 ^ (-(j:ℤ)) * √a) - C.χ (2 ^ (1-(j:ℤ)) * √a) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [ψ,low,scaled,Nat.cast_succ,show (1:ℤ) - (j + 1) = -(j:ℤ) by omega,
    zpow_neg,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,zpow_natCast,pow_succ,
    div_eq_inv_mul]

theorem companion_int {j : ℕ} (hj : 0 < j) (a : ℝ) :
    C.companion j a = C.χ (2 ^ (-(j:ℤ)-1) * √a) - C.χ (2 ^ (2-(j:ℤ)) * √a) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have he : -((j:ℤ)+1)-1 = -((j+2:ℕ):ℤ) := by omega
  have hf : 2-((j:ℤ)+1) = 1-(j:ℤ) := by omega
  simp only [companion,low,scaled,Nat.cast_succ,he,hf,zpow_neg,zpow_natCast,
    zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
  rw [div_eq_inv_mul,div_eq_inv_mul (√a),inv_div,show (j:ℤ)+1+1 = ((j+2:ℕ):ℤ) by omega,zpow_natCast]

end Cutoff
end Curvature.Heat.Bands
