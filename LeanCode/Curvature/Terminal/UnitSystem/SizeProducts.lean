import Curvature.Recovery.Balance
import Curvature.Terminal.Bounds.Production

/-!
# Products of sizes with the exact lowest size

For `st:fd190-3:initial`. The size of index zero is exactly `η`, the
others are `η + P_j`. The balance lemma interpolates between `η + P₀` and
the top size. Written as a ratio to `η`, a factor of index `r` costs at
most the power `Q^r`, so indices equal to zero cost nothing and the
constant does not depend on the number of factors.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Terminal.UnitSystem

section Real

variable {u : ℕ → ℝ} {η Q : ℝ} {n : ℕ}

/-- The product of interpolated sizes whose index sum is the top index. -/
theorem product_ratio (hη : 0 < η) (hQ : 1 ≤ Q) (h₀ : u 0 = η) (hn : 1 ≤ n)
    (hu : ∀ r, 0 ≤ u r) (hl : η ≤ u n)
    (h : ∀ r ≤ n, 1 ≤ r → u r ≤ Q * η ^ (1-(r:ℝ)/n) * u n ^ ((r:ℝ)/n))
    {k : ℕ} (hk : 1 ≤ k) (i : Fin k → ℕ) (hi : ∑ a, i a = n) :
    ∏ a, u (i a) ≤ Q ^ n * η ^ (k-1) * u n := by
  have hp : 0 < u n := hη.trans_le hl
  have hR : 0 < u n / η := div_pos hp hη
  have hn₀ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb (r : ℕ) (hr : r ≤ n) : u r ≤ η * (Q ^ r * (u n/η) ^ ((r:ℝ)/n)) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr₀
    · simp [h₀]
    have he : Q * η ^ (1-(r:ℝ)/n) * u n ^ ((r:ℝ)/n) = η * (Q * (u n/η) ^ ((r:ℝ)/n)) := by
      rw [Real.div_rpow hp.le hη.le,Real.rpow_sub hη,Real.rpow_one]
      have : η ^ ((r:ℝ)/n) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
      field_simp
    refine (h r hr hr₀).trans (he.trans_le (mul_le_mul_of_nonneg_left ?_ hη.le))
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hQ hr₀.ne') (Real.rpow_nonneg hR.le _)
  calc ∏ a, u (i a) ≤ ∏ a, η * (Q ^ i a * (u n/η) ^ ((i a:ℝ)/n)) :=
        Finset.prod_le_prod (fun a _ => hu _) fun a _ => hb _ ((Finset.single_le_sum
          (fun b _ => Nat.zero_le (i b)) (Finset.mem_univ a)).trans hi.le)
    _ = η ^ k * (Q ^ n * (u n/η)) := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
          Fintype.card_fin,Finset.prod_pow_eq_pow_sum,hi,← Real.rpow_sum_of_pos hR,
          ← Finset.sum_div,← Nat.cast_sum,hi,div_self hn₀,Real.rpow_one]
    _ = Q ^ n * η ^ (k-1) * u n := by
        obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [Nat.add_sub_cancel,pow_succ]
        field_simp

end Real

/-- The product bound of `terminal:bounds`(1) from the interpolated sizes.
The list may contain any number of zero indices. -/
theorem product_sizes {E : ℕ → ℝ≥0∞} {η Q : ℝ} {p : ℕ} (hη : 0 < η) (hQ : 1 ≤ Q)
    (h₀ : E 0 = ENNReal.ofReal η) (hm : Monotone E) (hf : ∀ r ≤ p, E r < ⊤)
    (h : ∀ n ≤ p, 1 ≤ n → ∀ r ≤ n, 1 ≤ r → (E r).toReal ≤
      Q * η ^ (1-(r:ℝ)/n) * (E n).toReal ^ ((r:ℝ)/n)) : ProductBound E (Q ^ p) η p := by
  intro k hk i hi
  have hQ₀ : 0 < Q := one_pos.trans_le hQ
  have h₁ : (E 0).toReal = η := by rw [h₀,ENNReal.toReal_ofReal hη.le]
  have hij (a) : i a ≤ p :=
    (Finset.single_le_sum (fun b _ => Nat.zero_le (i b)) (Finset.mem_univ a)).trans hi
  have hone : 1 ≤ ENNReal.ofReal (Q ^ p) := ENNReal.one_le_ofReal.mpr (one_le_pow₀ hQ)
  rcases Nat.eq_zero_or_pos (∑ a, i a) with hs | hs
  · have hz (a) : i a = 0 := Finset.sum_eq_zero_iff.mp hs a (Finset.mem_univ a)
    simp only [hz,Finset.sum_const_zero,h₀,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hk]
    exact le_mul_of_one_le_left zero_le hone
  set n := ∑ a, i a with hn
  have hl : η ≤ (E n).toReal := h₁.symm.trans_le
    (ENNReal.toReal_mono (hf n hi).ne (hm (Nat.zero_le n)))
  have hr := product_ratio (u := fun r => (E r).toReal) hη hQ h₁ hs
    (fun _ => ENNReal.toReal_nonneg) hl (h n hi hs) hk i hn.symm
  have hfin : ∏ a, E (i a) ≠ ⊤ := (ENNReal.prod_lt_top fun a _ => hf _ (hij a)).ne
  calc ∏ a, E (i a) = ENNReal.ofReal (∏ a, (E (i a)).toReal) := by
        rw [← ENNReal.toReal_prod,ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal (Q ^ n * η ^ (k-1) * (E n).toReal) := ENNReal.ofReal_le_ofReal hr
    _ = ENNReal.ofReal (Q ^ n) * ENNReal.ofReal η ^ (k-1) * E n := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow hη.le,ENNReal.ofReal_toReal (hf n hi).ne]
    _ ≤ ENNReal.ofReal (Q ^ p) * ENNReal.ofReal η ^ (k-1) * E n := by
        gcongr

/-- The constants of the balance lemma increase with the top index. -/
theorem balance_mono {n p : ℕ} (h : n ≤ p) :
    Sequence.InitialHierarchy.L n ≤ Recovery.Balance.constant p := by
  refine (Recovery.Balance.L_le_constant n).trans ?_
  unfold Recovery.Balance.constant
  have hc : (n:ℝ) ≤ p := Nat.cast_le.mpr h
  gcongr
  norm_num

theorem one_le_balance (p : ℕ) : 1 ≤ Recovery.Balance.constant p := by
  unfold Recovery.Balance.constant
  have h₁ : (1:ℝ) ≤ 3 ^ ((p:ℝ)^2/16) := Real.one_le_rpow (by norm_num) (by positivity)
  have h₂ : (0:ℝ) ≤ p := Nat.cast_nonneg p
  nlinarith

end Curvature.Terminal.UnitSystem
