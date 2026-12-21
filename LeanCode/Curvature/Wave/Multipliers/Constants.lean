import Curvature.Wave.TimeMultipliers
import Curvature.Wave.SmoothEvolution

/-!
# Constants and finite sums in the multiplier estimates

`st:a3-linear-wave:multipliers`. Use a single term for each multi-index.
The two combinatorial counts are independent of the target dimension.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave.Multipliers
open Sobolev Mixed

variable {d q : ℕ}

def D (d m : ℕ) : ℝ := ((d : ℝ)+1) ^ ((m : ℝ)/2)

def L (d m : ℕ) : ℝ := Real.sqrt (∑ α ∈ indices d m, (4 : ℝ) ^ (∑ j, α j))

def P (d m : ℕ) : ℝ := D d m * L d m

def Q (lam M : ℝ) : ℕ → ℝ
  | 0 => lam⁻¹
  | k+1 => Q lam M k * max 1 (lam⁻¹ * (2^(k+1)-1) * M)

theorem one_le_D (d m : ℕ) : 1 ≤ D d m :=
  Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)

theorem D_sq (d m : ℕ) : D d m ^ 2 = ((d : ℝ)+1) ^ m := by
  rw [D, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (d : ℝ)+1)]
  norm_num

theorem L_sq (d m : ℕ) : L d m ^ 2 = ∑ α ∈ indices d m, (4 : ℝ) ^ (∑ j, α j) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

theorem P_nonneg (d m : ℕ) : 0 ≤ P d m :=
  mul_nonneg (zero_le_one.trans (one_le_D _ _)) (Real.sqrt_nonneg _)

theorem Q_pos {lam : ℝ} (hlam : 0 < lam) (M : ℝ) (k : ℕ) : 0 < Q lam M k := by
  induction k with
  | zero => exact inv_pos.mpr hlam
  | succ k ih => exact mul_pos ih (zero_lt_one.trans_le (le_max_left _ _))

theorem Q_mono {lam : ℝ} (hlam : 0 < lam) (M : ℝ) : Monotone (Q lam M) :=
  monotone_nat_of_le_succ fun k =>
    le_mul_of_one_le_right (Q_pos hlam M k).le (le_max_left _ _)

theorem degree_step (α : MultiIndex d) (i : Fin d) :
    ∑ j, (α + unitIndex i) j = (∑ j, α j) + 1 := by
  simp [unitIndex, Finset.sum_add_distrib]

theorem total_binomial (α : MultiIndex d) :
    (∑ β ∈ subindices α, (binomial α β : ℝ)) = 2 ^ (∑ j, α j) := by
  induction α using index_induction with
  | base => simp
  | step α i ih =>
    have h := sum_binomial_step α i (fun _ _ => (1:ℝ))
    simp only [nsmul_eq_mul, mul_one, ← Finset.sum_mul, ih] at h
    rw [h,degree_step,pow_succ]
    ring

theorem nonzero_binomial (α : MultiIndex d) :
    (∑ β ∈ (subindices α).erase 0, (binomial α β : ℝ)) = 2 ^ (∑ j, α j) - 1 := by
  rw [Finset.sum_erase_eq_sub (by simp : (0 : MultiIndex d) ∈ subindices α), total_binomial]
  simp

theorem degree_sub_lt {α β : MultiIndex d} (hβ : β ∈ (subindices α).erase 0) :
    (∑ i, (α-β) i) < ∑ i, α i := by
  obtain ⟨hb,ha⟩ := Finset.mem_erase.mp hβ
  have he : (∑ i, (α-β) i) + ∑ i, β i = ∑ i, α i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (mem_subindices.mp ha i)
  have hn : (∑ i, β i) ≠ 0 := by simpa [funext_iff] using hb
  omega

theorem partial_bound (m : ℕ) (j : Fin d) (u : H d q ↑(m+1 : ℕ)) :
    ‖spatialPartial m j u‖ ≤ D d m * ‖u‖ :=
  (spatialPartial_bound m j u).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_D _ _))

end Curvature.Wave.Multipliers
