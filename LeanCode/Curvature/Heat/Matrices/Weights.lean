import Curvature.Heat.ProfileOperators.Scalar
import Mathlib.Data.Nat.Dist

/-!
# Constants and column sums for comparison of the heat resolutions

Lemma 22.25 (`st:heat-b:matrices`). Choose the least width for the
reverse comparison. The geometric column bound counts the diagonal
only once. Neither matrix depends on the bundle or on the leaf.
-/

open Filter Finset
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Heat.Profiles

open Profile (mass)

variable (p : Profiles)

def B : ℝ := 6 * 4^3 * mass p.n

def admissible (l : ℕ) : Prop :=
  4 ≤ l ∧ 2 * mass p.n * 4^(3-(l:ℤ)) + mass p.n * Real.exp (-(4^l)) ≤ 1/2

theorem exists_admissible : ∃ l, p.admissible l := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hs := ((tendsto_inv_atTop_zero.comp ht).const_mul
    (2 * mass p.n * (4:ℝ)^3)).add (he.const_mul (mass p.n))
  rw [mul_zero,mul_zero,add_zero] at hs
  obtain ⟨l,hl,hh⟩ := ((eventually_ge_atTop (4:ℕ)).and
    (hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  refine ⟨l,hl,?_⟩
  rw [zpow_sub₀ (by norm_num : (4:ℝ) ≠ 0),zpow_natCast,div_eq_mul_inv,← mul_assoc]
  exact hh.le

open scoped Classical in
def L : ℕ := Nat.find p.exists_admissible

theorem L_spec : p.admissible p.L := by
  classical
  exact Nat.find_spec p.exists_admissible

theorem L_min {l : ℕ} (hl : p.admissible l) : p.L ≤ l := by
  classical
  exact Nat.find_min' p.exists_admissible hl

def I (k : ℕ) : Finset ℕ := Icc (k - p.L) (k + p.L)
def M (j k : ℕ) : ℝ := p.B * (4:ℝ)⁻¹ ^ Nat.dist j k
def M' (k j : ℕ) : ℝ := if j ∈ p.I k then 2 else 0
def K₀ := 5 * p.B / 3
def K₀' : ℝ := 2 * (2 * (p.L:ℝ) + 1)

theorem B_pos : 0 < p.B := by
  have := Profile.mass_one_le p.moments
  unfold B
  positivity

theorem M_pos (j k : ℕ) : 0 < p.M j k := by
  have := p.B_pos
  unfold M
  positivity

theorem K₀_pos : 0 < p.K₀ := by
  have := p.B_pos
  unfold K₀
  positivity

theorem M'_nonneg (k j : ℕ) : 0 ≤ p.M' k j := by unfold M'; split <;> norm_num

theorem K₀'_pos : 0 < p.K₀' := by unfold K₀'; positivity

theorem M_eq (j k : ℕ) : p.M j k = p.B * 4^(-|(j:ℤ)-k|) := by
  have he : |(j:ℤ)-k| = (Nat.dist j k : ℤ) := by
    rcases le_total j k with h|h
    · rw [abs_of_nonpos (by omega),Nat.dist_eq_sub_of_le h]
      omega
    · rw [abs_of_nonneg (by omega),Nat.dist_eq_sub_of_le_right h]
      omega
  rw [he,zpow_neg,zpow_natCast,M,inv_pow]

theorem mem_I {j k : ℕ} : j ∈ p.I k ↔ Nat.dist j k ≤ p.L := by
  rw [I,mem_Icc,Nat.dist]
  omega

theorem I_symm {j k : ℕ} : j ∈ p.I k ↔ k ∈ p.I j := by
  rw [p.mem_I,p.mem_I,Nat.dist_comm]

theorem I_card (k : ℕ) : #(p.I k) ≤ 2*p.L + 1 := by
  rw [I,Nat.card_Icc]
  omega

private theorem geometric (t : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f ↑t) :
    ∑ j ∈ t, (4:ℝ)⁻¹ ^ f j ≤ 4/3 := by
  have hp : (0:ℝ) ≤ 4⁻¹ := by norm_num
  have hl : (4:ℝ)⁻¹ < 1 := by norm_num
  have h := (summable_geometric_of_lt_one hp hl).sum_le_tsum (t.image f)
    (fun _ _ => pow_nonneg hp _)
  rw [sum_image hf,tsum_geometric_of_lt_one hp hl] at h
  exact h.trans_eq (by norm_num)

private theorem dist_sum (s : Finset ℕ) (k : ℕ) :
    ∑ j ∈ s, (4:ℝ)⁻¹ ^ Nat.dist j k ≤ 5/3 := by
  rw [← sum_filter_add_sum_filter_not s (fun j => k ≤ j),
    show (5:ℝ)/3 = 4/3 + 4⁻¹*(4/3) by norm_num]
  apply add_le_add
  · apply geometric _ (fun j => Nat.dist j k)
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    simp only [Nat.dist] at he
    omega
  · let t := s.filter (fun j => ¬ k ≤ j)
    let f := fun j => k-j-1
    have hf : Set.InjOn f ↑t := by
      intro a ha b hb he
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      unfold f at he
      omega
    refine le_trans (b := 4⁻¹ * ∑ j ∈ t, (4:ℝ)⁻¹ ^ f j) ?_
      (mul_le_mul_of_nonneg_left (geometric t f hf) (by norm_num))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun j hj => by
      have hj' := (mem_filter.mp hj).2
      rw [show Nat.dist j k = f j + 1 by unfold Nat.dist f; omega,pow_succ'])

theorem M_sum (k : ℕ) (s : Finset ℕ) : ∑ j ∈ s, p.M j k ≤ p.K₀ := by
  unfold M K₀
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (dist_sum s k) p.B_pos.le).trans_eq (by ring)

theorem M_summable (k : ℕ) : Summable (fun j => p.M j k) :=
  summable_of_sum_le (fun j => (p.M_pos j k).le) (p.M_sum k)

theorem M_column (k : ℕ) : ∑' j, p.M j k ≤ p.K₀ :=
  Real.tsum_le_of_sum_le (fun j => (p.M_pos j k).le) (p.M_sum k)

theorem M'_summable (j : ℕ) : Summable (fun k => p.M' k j) :=
  summable_of_ne_finset_zero (s := p.I j) fun _ hk =>
    if_neg (mt p.I_symm.mp hk)

theorem M'_column (j : ℕ) : ∑' k, p.M' k j ≤ p.K₀' := by
  rw [tsum_eq_sum (f := fun k => p.M' k j) (s := p.I j) (fun _ hk => if_neg (mt p.I_symm.mp hk))]
  have hc : (#(p.I j):ℝ) ≤ 2 * (p.L:ℝ) + 1 := by exact_mod_cast p.I_card j
  rw [sum_congr rfl (show ∀ k ∈ p.I j, p.M' k j = 2 from
    fun _ hk => if_pos (p.I_symm.mpr hk)),sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem M_column_enorm (k : ℕ) :
    ∑' j, ENNReal.ofReal (p.M j k) ≤ ENNReal.ofReal p.K₀ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (p.M_pos j k).le) (p.M_summable k)]
  exact ENNReal.ofReal_le_ofReal (p.M_column k)

theorem M'_column_enorm (j : ℕ) :
    ∑' k, ENNReal.ofReal (p.M' k j) ≤ ENNReal.ofReal p.K₀' := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => p.M'_nonneg k j) (p.M'_summable j)]
  exact ENNReal.ofReal_le_ofReal (p.M'_column j)

end Curvature.Heat.Profiles
