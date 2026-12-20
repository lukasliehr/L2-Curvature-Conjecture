import Curvature.Extension.Classical.Weight
import Curvature.Extension.Classical.Words
import Curvature.Weighted.Sums

/-!
# Cartesian sum and ordered square-sum norms

Definition 42.1, `st:classical-extension:notation`. All norm comparisons
hold in extended nonnegative reals. Each ordered derivative is an entry
in a finite Hilbert sum. The integral identity groups the entries by order.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

private theorem sum_sq_bound {ι : Type*} [Fintype ι] (u : ι → ℝ≥0∞) :
    (∑ i, u i ^ 2) ≤ (∑ i, u i) ^ 2 ∧
    (∑ i, u i) ^ 2 ≤ Fintype.card ι * ∑ i, u i ^ 2 := by
  constructor
  · rw [sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_right (Finset.single_le_sum (f := u) (fun _ _ => zero_le)
        (Finset.mem_univ i)) _
  · by_cases ht : (∑ i, u i) = ⊤
    · obtain ⟨i, hi, htop⟩ := ENNReal.sum_eq_top.mp ht
      have hcard : Fintype.card ι ≠ 0 := (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
      have hs : (∑ j, u j ^ 2) = ⊤ := ENNReal.sum_eq_top.mpr
        ⟨i, hi, by rw [htop]; simp⟩
      rw [hs, ENNReal.mul_top (by exact_mod_cast hcard)]
      exact le_top
    have hu := ENNReal.sum_lt_top.mp (lt_top_iff_ne_top.mpr ht)
    have hsq (i : ι) (hi : i ∈ Finset.univ) : u i ^ 2 < ⊤ :=
      ENNReal.pow_lt_top_iff.mpr (Or.inl (hu i hi))
    have hr := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι))
      (ENNReal.sum_lt_top.mpr hsq).ne
    rw [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top ht) hr,
      ENNReal.toReal_pow, ENNReal.toReal_sum (fun i hi => (hu i hi).ne),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i hi => (hsq i hi).ne)]
    simpa [ENNReal.toReal_pow] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1 : ℝ)) (fun i => (u i).toReal)

private theorem sqrt_mul (n : ℕ) (u : ℝ≥0∞) :
    ((n : ℝ≥0∞) * u) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt n) * u ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_natCast]

private theorem sqrt_sq (u : ℝ≥0∞) : (u ^ 2) ^ (1 / 2 : ℝ) = u := by
  rw [← ENNReal.rpow_two, one_div, ENNReal.rpow_rpow_inv two_ne_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Region} {s : ℕ} {ν : ℝ} {f g : X → E}

def orderedSq (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) : ℝ≥0∞ :=
  ∑ σ : Word s, termNorm U ν (toIndex σ).val f ^ 2

def orderedNorm (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) : ℝ≥0∞ :=
  orderedSq U s ν f ^ (1 / 2 : ℝ)

theorem orderedNorm_sq (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) :
    orderedNorm U s ν f ^ 2 = orderedSq U s ν f := by
  rw [orderedNorm, one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]

theorem sum_comparison (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) :
    multiNorm U s ν f ≤ sumNorm U s ν f ∧
    sumNorm U s ν f ≤ ENNReal.ofReal (Real.sqrt (Fintype.card (JetIndex s))) *
      multiNorm U s ν f := by
  obtain ⟨hl, hu⟩ := sum_sq_bound (fun α : JetIndex s => termNorm U ν α.val f)
  exact ⟨(ENNReal.rpow_le_rpow hl (by positivity : 0 ≤ (1 / 2 : ℝ))).trans_eq (sqrt_sq _),
    (sqrt_sq _).symm.trans_le ((ENNReal.rpow_le_rpow hu (by positivity : 0 ≤ (1 / 2 : ℝ))).trans_eq
      (sqrt_mul _ _))⟩

theorem ordered_comparison (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) :
    multiNorm U s ν f ≤ orderedNorm U s ν f ∧
    orderedNorm U s ν f ≤ ENNReal.ofReal (Real.sqrt s.factorial) * multiNorm U s ν f := by
  obtain ⟨hl, hu⟩ := sum_word_bounds (fun α : JetIndex s => termNorm U ν α.val f ^ 2)
  exact ⟨ENNReal.rpow_le_rpow hl (by positivity),
    (ENNReal.rpow_le_rpow hu (by positivity : 0 ≤ (1 / 2 : ℝ))).trans_eq (sqrt_mul _ _)⟩

theorem ordered_finite_iff : orderedNorm U s ν f < ⊤ ↔ multiNorm U s ν f < ⊤ := by
  obtain ⟨hl, hu⟩ := ordered_comparison U s ν f
  exact ⟨fun h => hl.trans_lt h, fun h => hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

def orderFactor (ν : ℝ) (j : ℕ) (x : X) := p x ^ ((j : ℝ) - ν - 3 / 2)

theorem multiplier_toIndex (ν : ℝ) (σ : Word s) (x : X) :
    multiplier ν (toIndex σ).val x = orderFactor ν σ.1.val x := by
  rw [multiplier, exponent, degree_toIndex]
  rfl

variable [CompleteSpace E]

theorem term_measurable (hf : LocalSobolev U s f) (ν : ℝ) (α : JetIndex s) :
    AEStronglyMeasurable (term U ν α.val f) (vol U) :=
  (continuous_multiplier ν α.val).aestronglyMeasurable.smul
    (hf.derivative_local α).aestronglyMeasurable

/-- At each spatial order the array length in the manuscript is the
square sum over all strings, including the empty word at order zero. -/
theorem orderedSq_eq_integral (hf : LocalSobolev U s f) (ν : ℝ) :
    orderedSq U s ν f = ∑ j : Fin (s + 1),
      eLpNorm (fun x => orderFactor ν j.val x * ‖ordered U j.val f x‖) 2 (vol U) ^ 2 := by
  rw [orderedSq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [termNorm, eLpNorm_two_sq]
  have hm (σ : StringIndex j.val) :
      AEMeasurable (fun x => ‖term U ν (toIndex (m := s) ⟨j, σ⟩).val f x‖ₑ ^ 2) (vol U) :=
    (term_measurable hf ν (toIndex ⟨j, σ⟩)).enorm.pow_const _
  rw [← lintegral_finsetSum' _ (fun σ _ => hm σ)]
  apply lintegral_congr
  intro x
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [term, multiplier_toIndex,
    norm_smul, mul_pow, norm_mul, norm_norm, ordered_norm_sq, Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rfl

theorem term_congr (hf : LocalSobolev U s f) (he : f =ᵐ[vol U] g)
    (ν : ℝ) (α : JetIndex s) : term U ν α.val f =ᵐ[vol U] term U ν α.val g := by
  filter_upwards [hf.derivative_congr he α] with x hx
  rw [term, term, hx]

theorem Mem.congr (hf : Mem U s ν f) (he : f =ᵐ[vol U] g) : Mem U s ν g :=
  mem_iff.mpr ((mem_iff.mp hf).congr he)

theorem norms_congr (hf : LocalSobolev U s f) (he : f =ᵐ[vol U] g) (ν : ℝ) :
    multiNorm U s ν f = multiNorm U s ν g ∧ sumNorm U s ν f = sumNorm U s ν g ∧
      orderedNorm U s ν f = orderedNorm U s ν g := by
  have ht (α : JetIndex s) : termNorm U ν α.val f = termNorm U ν α.val g :=
    eLpNorm_congr_ae (term_congr hf he ν α)
  unfold multiNorm multiSq sumNorm orderedNorm orderedSq
  simp only [ht, and_self]

end Curvature.Extension.Classical
