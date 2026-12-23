import Curvature.Terminal.Interpolation.Factors

/-!
# Strictly sublinear products

For `st:terminal-all:interpolation`. Two factors use the exponents three
and six with the larger index in the third power norm. For more factors
all indices admit the supremum bound, and three factors use the sixth
power norm.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal.Interpolation

open Harmonic (X)
open Weighted (vol)

variable {m j : ℕ} {A R ρ : ℝ}

section

variable (hA : 0 ≤ A) (hR : 1 ≤ R) (hρ : 1 ≤ ρ)
include hA hR hρ

private theorem ordered_pair {a b : ℕ} {v w : X → ℝ} (hv : Derivative m A R ρ a v)
    (hw : Derivative m A R ρ b w) (hab : a ≤ b) (hj : a + b = j) (hm : j ≤ m) :
    MemLp (fun x => v x * w x) 2 (vol (Weighted.ball ρ)) ∧
      (eLpNorm (fun x => v x * w x) 2 (vol (Weighted.ball ρ))).toReal ≤
        (factorConstant m * A) ^ 2 * R ^ (2*j-1) := by
  obtain ⟨h₆,hb₆⟩ := hv.six_le hA hR hρ (by omega)
  obtain ⟨h₃,hb₃⟩ := hw.three_le hA hR hρ (by omega)
  obtain ⟨hp,hb⟩ := mul_le_lengths Lengths.reciprocal_six_three h₆ h₃
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hC : 0 ≤ factorConstant m := zero_le_one.trans (factorConstant_ge m)
  refine ⟨hp,hb.trans ((mul_le_mul hb₆ hb₃ ENNReal.toReal_nonneg (by positivity)).trans_eq ?_)⟩
  rw [show 2*j-1 = 2*a + (2*b-1) by omega,pow_add]
  ring

/-- Two factors. -/
theorem pair_le {a b : ℕ} {v w : X → ℝ} (hv : Derivative m A R ρ a v)
    (hw : Derivative m A R ρ b w) (hj : a + b = j) (hm : j ≤ m) :
    MemLp (fun x => v x * w x) 2 (vol (Weighted.ball ρ)) ∧
      (eLpNorm (fun x => v x * w x) 2 (vol (Weighted.ball ρ))).toReal ≤
        (factorConstant m * A) ^ 2 * R ^ (2*j-1) := by
  rcases le_total a b with h | h
  · exact ordered_pair hA hR hρ hv hw h hj hm
  · simpa only [mul_comm (v _)] using ordered_pair hA hR hρ hw hv h (by omega) hm

/-- Three factors in the sixth power norm. -/
theorem triple_le {a b c : ℕ} {u v w : X → ℝ} (hu : Derivative m A R ρ a u)
    (hv : Derivative m A R ρ b v) (hw : Derivative m A R ρ c w)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    MemLp (fun x => u x * v x * w x) 2 (vol (Weighted.ball ρ)) ∧
      (eLpNorm (fun x => u x * v x * w x) 2 (vol (Weighted.ball ρ))).toReal ≤
        (factorConstant m * A) ^ 3 * R ^ (2*(a+b+c)) := by
  obtain ⟨h₁,hb₁⟩ := hu.six_le hA hR hρ ha
  obtain ⟨h₂,hb₂⟩ := hv.six_le hA hR hρ hb
  obtain ⟨h₃,hb₃⟩ := hw.six_le hA hR hρ hc
  have h66 : (3:ℝ≥0∞)⁻¹ = 6⁻¹ + 6⁻¹ := by
    rw [← two_mul,show (6:ℝ≥0∞) = 2*3 by norm_num,ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]
  have h36 : (2:ℝ≥0∞)⁻¹ = 3⁻¹ + 6⁻¹ := by
    rw [add_comm]
    exact Lengths.reciprocal_six_three
  obtain ⟨hp,hq⟩ := mul_le_lengths h66 h₁ h₂
  obtain ⟨hr,hs⟩ := mul_le_lengths h36 hp h₃
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hC : 0 ≤ factorConstant m := zero_le_one.trans (factorConstant_ge m)
  refine ⟨hr,hs.trans ((mul_le_mul (hq.trans (mul_le_mul hb₁ hb₂ ENNReal.toReal_nonneg
    (by positivity))) hb₃ ENNReal.toReal_nonneg (by positivity)).trans_eq ?_)⟩
  rw [show 2*(a+b+c) = 2*a+2*b+2*c by ring,pow_add,pow_add]
  ring

/-- Any number of factors in the supremum norm. -/
theorem rest_le {e : ℕ} {b : Fin e → ℕ} {v : Fin e → X → ℝ}
    (hv : ∀ i, Derivative m A R ρ (b i) (v i)) (hb : ∀ i, b i < m) {x : X}
    (hx : x ∈ Weighted.ball ρ) :
    ‖∏ i, v i x‖ ≤ (factorConstant m * A) ^ e * R ^ (2 * ∑ i, (b i + 1)) := by
  rw [norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    fun i _ => (hv i).sup_le hA hR hρ (hb i) hx).trans_eq ?_
  simp only [← mul_assoc]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum,← Finset.mul_sum]

/-- The product estimate for every number of factors. -/
theorem product_le {d : ℕ} (hd : 2 ≤ d) {b : Fin d → ℕ} {v : Fin d → X → ℝ}
    (hv : ∀ i, Derivative m A R ρ (b i) (v i)) (hj : ∑ i, (b i + 1) = j + 2) (hm : j ≤ m) :
    MemLp (fun x => ∏ i, v i x) 2 (vol (Weighted.ball ρ)) ∧
      (eLpNorm (fun x => ∏ i, v i x) 2 (vol (Weighted.ball ρ))).toReal ≤
        (factorConstant m * A) ^ d * R ^ (2*j-1) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hC : 0 ≤ factorConstant m := zero_le_one.trans (factorConstant_ge m)
  obtain rfl | ⟨e,rfl⟩ : d = 2 ∨ ∃ e, d = e + 3 := by
    rcases hd.eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr ⟨d-3,by omega⟩
  · simp only [Fin.prod_univ_two]
    rw [Fin.sum_univ_two] at hj
    exact pair_le hA hR hρ (hv 0) (hv 1) (by omega) hm
  have hsum := hj
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at hj
  set S := ∑ i : Fin e, (b i.succ.succ.succ + 1) with hS
  have hcard : e ≤ S := by
    simpa [hS] using Finset.card_nsmul_le_sum Finset.univ
      (fun i : Fin e => b i.succ.succ.succ + 1) 1 (fun _ _ => by omega)
  have hrest (i : Fin e) : b i.succ.succ.succ + 1 ≤ S :=
    Finset.single_le_sum (f := fun i : Fin e => b i.succ.succ.succ + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨ht,hb⟩ := triple_le hA hR hρ (hv 0) (hv (Fin.succ 0)) (hv (Fin.succ (Fin.succ 0)))
    (by omega) (by omega) (by omega)
  have hP {x : X} (hx : x ∈ Weighted.ball ρ) :=
    rest_le hA hR hρ (fun i : Fin e => hv i.succ.succ.succ)
      (fun i => by have := hrest i; omega) hx
  have he (x : X) : ∏ i, v i x = v 0 x * v (Fin.succ 0) x * v (Fin.succ (Fin.succ 0)) x *
      ∏ i : Fin e, v i.succ.succ.succ x := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
    ring
  set P := (factorConstant m * A) ^ e * R ^ (2*S) with hPdef
  have hP₀ : 0 ≤ P := by positivity
  have hbound : ∀ᵐ x ∂vol (Weighted.ball ρ), ‖∏ i, v i x‖ ≤
      P * ‖v 0 x * v (Fin.succ 0) x * v (Fin.succ (Fin.succ 0)) x‖ := by
    filter_upwards [ae_restrict_mem (Weighted.ball ρ).isOpen.measurableSet] with x hx
    rw [he,norm_mul,mul_comm P]
    exact mul_le_mul_of_nonneg_left (hP hx) (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun x => ∏ i, v i x) (vol (Weighted.ball ρ)) :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ => (hv i).memLp_two.1
  refine ⟨ht.of_le_mul hmeas hbound,?_⟩
  have hl := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hbound 2
  have hl' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.2.ne) hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hP₀] at hl'
  refine hl'.trans ((mul_le_mul_of_nonneg_left hb hP₀).trans ?_)
  rw [hPdef,show (factorConstant m * A) ^ e * R ^ (2*S) * ((factorConstant m * A) ^ 3 *
    R ^ (2*(b 0 + b (Fin.succ 0) + b (Fin.succ (Fin.succ 0))))) =
      (factorConstant m * A) ^ (e+3) *
        R ^ (2*S + 2*(b 0 + b (Fin.succ 0) + b (Fin.succ (Fin.succ 0)))) by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)

end

end Curvature.Terminal.Interpolation
