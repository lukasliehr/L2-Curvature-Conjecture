import Curvature.Extension.Classical.Norms
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

/-!
# Comparing Cartesian weight conventions

`st:weighted:conventions`. Keep the extended norms throughout, including
for data that do not belong to the global weighted space. Reuse the
ordered-word multiplicities and the Cartesian sum norm for the base
`1 + ‖x‖`. The two remaining bases are the Sobolev weight and the radius.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Weighted

open Extension.Classical (Word toIndex sum_word_bounds multiNorm sumNorm)
local notation "C" => Extension.Classical.p

/-- Add one coordinate for the difference between the maximum order
and the actual derivative order. -/
private def jetEquiv (s : ℕ) :
    JetIndex s ≃ {a : Option (Fin 3) → ℕ // ∑ i, a i = s} where
  toFun α := ⟨fun i => i.elim (s - degree α.val) α.val, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel (mem_indices.mp α.property)⟩
  invFun a := ⟨fun i => a.val (some i), mem_indices.mpr (by
    have he := a.property
    rw [Fintype.sum_option] at he
    exact (Nat.le_add_left _ _).trans_eq he)⟩
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have he := a.property
      rw [Fintype.sum_option] at he
      exact Nat.sub_eq_of_eq_add he.symm
    | some => rfl

theorem jetIndex_card (s : ℕ) :
    Fintype.card (JetIndex s) = (s + 3).choose 3 := by
  rw [Fintype.card_congr ((jetEquiv s).trans (Sym.equivNatSumOfFintype _ s).symm),
    Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
    show 3 + 1 + s - 1 = s + 3 by omega, Nat.choose_symm_add]

/-- Largest absolute exponent among exactly the orders from zero to s. -/
def maxExponent (s : ℕ) (δ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a : Fin (s + 1) => |(a.val : ℝ) - δ - 3/2|)

private theorem le_max {s : ℕ} (δ : ℝ) (a : Fin (s+1)) :
    |(a.val : ℝ) - δ - 3/2| ≤ maxExponent s δ := by
  let g (j : Fin (s+1)) := |(j.val : ℝ) - δ - 3/2|
  change g a ≤ Finset.univ.sup' Finset.univ_nonempty g
  exact Finset.le_sup' g (Finset.mem_univ a)

private theorem power_le {a b t P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : a ≤ Real.sqrt 2 * b) (hl : b ≤ Real.sqrt 2 * a) (hn : |t| ≤ P) :
    a ^ t ≤ 2 ^ (P / 2) * b ^ t := by
  have hh : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have he : Real.sqrt 2 ^ P = 2 ^ (P / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [← he, ← div_le_iff₀ (Real.rpow_pos_of_pos hb _), ← Real.div_rpow ha.le hb.le]
  rcases le_total 0 t with ht | ht
  · exact (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hb).mpr hu) ht).trans
      (Real.rpow_le_rpow_of_exponent_le hh ((le_abs_self t).trans hn))
  · rw [show (a/b) ^ t = (b/a) ^ (-t) by
      rw [← inv_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]]
    exact (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ha).mpr hl) (neg_nonneg.mpr ht)).trans
      (Real.rpow_le_rpow_of_exponent_le hh ((neg_le_abs t).trans hn))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {f : X → E}

private def entry (b : X → ℝ) (Ω : Region) (δ : ℝ) (f : X → E) (α : Index) :=
  eLpNorm (fun x => b x ^ exponent δ α • derivative Ω α f x) 2 (vol Ω)

/-- Square-sum over one representative of each multi-index with prescribed radial base. -/
def normAt (b : X → ℝ) (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) : ℝ≥0∞ :=
  (∑ α : JetIndex s, entry b Ω δ f α.val ^ 2) ^ (1 / 2 : ℝ)

/-- Square-sum of the full ordered arrays, with the same base. -/
def orderedAt (b : X → ℝ) (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) : ℝ≥0∞ :=
  (∑ j : Fin (s+1), eLpNorm
    (fun x => b x ^ ((j.val : ℝ) - δ - 3/2) • ordered Ω j.val f x) 2 (vol Ω) ^ 2) ^
      (1 / 2 : ℝ)

theorem normAt_weight (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) :
    normAt weight Ω s δ f = weightedNorm Ω s δ f := rfl

theorem normAt_one_add (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) :
    normAt C Ω s δ f = multiNorm Ω s δ f := rfl

private theorem sum_bound {ι : Type*} [Fintype ι] {u v : ι → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ i, u i ≤ c * v i) :
    (∑ i, u i ^ 2) ^ (1 / 2 : ℝ) ≤ c * (∑ i, v i ^ 2) ^ (1 / 2 : ℝ) := by
  have hu : ∑ i, u i ^ 2 ≤ c ^ 2 * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (pow_le_pow_left₀ (zero_le) (h i) 2).trans_eq (mul_pow _ _ _)
  refine (ENNReal.rpow_le_rpow hu (by positivity : 0 ≤ (1/2 : ℝ))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_rpow_inv two_ne_zero]

private theorem factor_bound {b c : X → ℝ}
    (h : ∀ x ∈ (Ω : Set X), 0 < b x ∧ 0 < c x ∧
      b x ≤ Real.sqrt 2 * c x ∧ c x ≤ Real.sqrt 2 * b x)
    {p : ℝ} (hp : |p| ≤ maxExponent s δ) (u : X → E) :
      eLpNorm (fun x => b x ^ p • u x) 2 (vol Ω) ≤
        ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) *
        eLpNorm (fun x => c x ^ p • u x) 2 (vol Ω) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    obtain ⟨hb,hc,hu,hl⟩ := h x hx
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hb.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hc.le _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (power_le hb hc hu hl hp) (norm_nonneg _)

private theorem replace_base {b c : X → ℝ}
    (h : ∀ x ∈ (Ω : Set X), 0 < b x ∧ 0 < c x ∧
      b x ≤ Real.sqrt 2 * c x ∧ c x ≤ Real.sqrt 2 * b x) (s : ℕ) (δ : ℝ) (f : X → E) :
    normAt b Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * normAt c Ω s δ f ∧
    orderedAt b Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * orderedAt c Ω s δ f := by
  constructor
  · unfold normAt
    apply sum_bound
    intro α
    let j : Fin (s+1) := ⟨degree α.val, Nat.lt_succ_of_le (mem_indices.mp α.property)⟩
    have hp : |exponent δ α.val| ≤ maxExponent s δ := le_max δ j
    unfold entry
    exact factor_bound h hp (derivative Ω α.val f)
  · unfold orderedAt
    apply sum_bound
    intro j
    exact factor_bound h (le_max δ j) (ordered Ω j.val f)

private theorem cancel_power {P : ℝ} {a b : ℝ≥0∞}
    (h : a ≤ ENNReal.ofReal (2 ^ (P/2)) * b) :
    ENNReal.ofReal (2 ^ (-P/2)) * a ≤ b := by
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
    show -P/2 + P/2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

private theorem both_bases {b : X → ℝ}
    (h : ∀ x ∈ (Ω : Set X), 0 < b x ∧ b x ≤ Real.sqrt 2 * weight x ∧
      weight x ≤ Real.sqrt 2 * b x) (s : ℕ) (δ : ℝ) (f : X → E) :
    ENNReal.ofReal (2 ^ (-maxExponent s δ / 2)) * normAt b Ω s δ f ≤ weightedNorm Ω s δ f ∧
    weightedNorm Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * normAt b Ω s δ f ∧
    ENNReal.ofReal (2 ^ (-maxExponent s δ / 2)) * orderedAt b Ω s δ f ≤ orderedAt weight Ω s δ f ∧
    orderedAt weight Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * orderedAt b Ω s δ f := by
  have h₁ := replace_base (Ω := Ω) (b := b) (c := weight)
    (fun x hx => ⟨(h x hx).1, weight_pos x, (h x hx).2⟩) s δ f
  have h₂ := replace_base (Ω := Ω) (b := weight) (c := b)
    (fun x hx => ⟨weight_pos x, (h x hx).1, (h x hx).2.2, (h x hx).2.1⟩) s δ f
  exact ⟨cancel_power h₁.1, h₂.1, cancel_power h₁.2, h₂.2⟩

/-- The factor for replacing the Sobolev weight by `1+r` is the same
for ordered arrays and for the sum over multi-indices. -/
theorem one_add_comparison (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) :
    ENNReal.ofReal (2 ^ (-maxExponent s δ / 2)) * multiNorm Ω s δ f ≤ weightedNorm Ω s δ f ∧
    weightedNorm Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * multiNorm Ω s δ f ∧
    ENNReal.ofReal (2 ^ (-maxExponent s δ / 2)) * orderedAt C Ω s δ f ≤ orderedAt weight Ω s δ f ∧
    orderedAt weight Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * orderedAt C Ω s δ f := by
  apply both_bases (b := C)
  intro x _
  obtain ⟨hl,hu⟩ := Extension.Classical.weight_comparison x
  have hp := Extension.Classical.p_pos x
  exact ⟨hp, hu, hl.trans (le_mul_of_one_le_left hp.le (Real.one_le_sqrt.mpr (by norm_num)))⟩

/-- On exterior subdomains the radius itself may also be used. -/
theorem radius_comparison (ho : Ω ≤ exterior 1) (s : ℕ) (δ : ℝ) (f : X → E) :
    ENNReal.ofReal (2 ^ (-maxExponent s δ / 2)) * normAt norm Ω s δ f ≤ weightedNorm Ω s δ f ∧
    weightedNorm Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * normAt norm Ω s δ f ∧
    ENNReal.ofReal (2 ^ (-maxExponent s δ / 2)) * orderedAt norm Ω s δ f ≤ orderedAt weight Ω s δ f ∧
    orderedAt weight Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * orderedAt norm Ω s δ f := by
  apply both_bases (b := norm)
  intro x hx
  have hr : 1 < ‖x‖ := ho hx
  have hw : weight x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hc : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  refine ⟨zero_lt_one.trans hr, le_of_sq_le_sq ?_ (mul_nonneg hc (weight_pos x).le),
    le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))⟩
  · rw [mul_pow, hw, Real.sq_sqrt (by norm_num)]
    nlinarith
  · rw [mul_pow, hw, Real.sq_sqrt (by norm_num)]
    nlinarith

/-- All four bounds involving the sum of the Cartesian terms, with
the exact binomial coefficient in the two dimension-dependent bounds. -/
theorem cartesian_comparison (Ω : Region) (s : ℕ) (δ : ℝ) (f : X → E) :
    multiNorm Ω s δ f ≤ sumNorm Ω s δ f ∧
    sumNorm Ω s δ f ≤ ENNReal.ofReal (Real.sqrt ((s+3).choose 3)) * multiNorm Ω s δ f ∧
    ENNReal.ofReal (2 ^ (-maxExponent s δ / 2)) *
        (ENNReal.ofReal (Real.sqrt ((s+3).choose 3)))⁻¹ * sumNorm Ω s δ f ≤ weightedNorm Ω s δ f ∧
    weightedNorm Ω s δ f ≤ ENNReal.ofReal (2 ^ (maxExponent s δ / 2)) * sumNorm Ω s δ f := by
  obtain ⟨hl,hu⟩ := Extension.Classical.sum_comparison Ω s δ f
  rw [jetIndex_card] at hu
  obtain ⟨hl',hu',_⟩ := one_add_comparison Ω s δ f
  refine ⟨hl, hu, ?_, hu'.trans (mul_le_mul_right hl _)⟩
  rw [mul_assoc]
  refine le_trans (mul_le_mul_right (mul_le_mul_right hu _) _) ?_
  have hcard : 0 < (s+3).choose 3 := Nat.choose_pos (by omega)
  rw [← mul_assoc (ENNReal.ofReal _)⁻¹, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_mul]
  exact hl'

section Ordered

variable [CompleteSpace E]

private theorem orderedAt_words (hf : LocalSobolev Ω s f) (δ : ℝ) {b : X → ℝ}
    (hb : Measurable b) :
    orderedAt b Ω s δ f =
      (∑ σ : Word s, entry b Ω δ f (toIndex σ).val ^ 2) ^ (1 / 2 : ℝ) := by
  rw [orderedAt, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let u (σ : StringIndex j.val) (x : X) :=
    b x ^ exponent δ (toIndex (m := s) ⟨j,σ⟩).val • derivative Ω (toIndex ⟨j,σ⟩).val f x
  have hm (σ : StringIndex j.val) : AEMeasurable (fun x => ‖u σ x‖ₑ ^ 2) (vol Ω) :=
    (((hb.pow_const _).aestronglyMeasurable.smul
      (hf.derivative_local (toIndex ⟨j,σ⟩)).aestronglyMeasurable).enorm.pow_const _)
  simp only [entry, eLpNorm_two_sq]
  rw [← lintegral_finsetSum' _ (fun σ _ => hm σ)]
  apply lintegral_congr
  intro x
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [u,
    exponent, Extension.Classical.degree_toIndex, norm_smul, mul_pow, ordered_norm_sq,
    Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rfl

/-- Ordered arrays count each multi-index between once and s! times.
This holds for all three measurable bases, including the empty word,
and for any complete normed target including the zero space. -/
theorem ordered_comparison (hf : LocalSobolev Ω s f) (δ : ℝ) {b : X → ℝ}
    (hb : Measurable b) :
    normAt b Ω s δ f ≤ orderedAt b Ω s δ f ∧
    orderedAt b Ω s δ f ≤ ENNReal.ofReal (Real.sqrt s.factorial) * normAt b Ω s δ f := by
  rw [orderedAt_words hf δ hb, normAt]
  obtain ⟨hl,hu⟩ := sum_word_bounds (fun α : JetIndex s => entry b Ω δ f α.val ^ 2)
  refine ⟨ENNReal.rpow_le_rpow hl (by positivity),
    (ENNReal.rpow_le_rpow hu (by positivity : 0 ≤ (1/2 : ℝ))).trans_eq ?_⟩
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_natCast]

theorem ordered_weight_comparison (hf : LocalSobolev Ω s f) (δ : ℝ) :
    weightedNorm Ω s δ f ≤ orderedAt weight Ω s δ f ∧
    orderedAt weight Ω s δ f ≤ ENNReal.ofReal (Real.sqrt s.factorial) * weightedNorm Ω s δ f :=
  ordered_comparison hf δ weight_smooth.continuous.measurable

theorem ordered_one_add_comparison (hf : LocalSobolev Ω s f) (δ : ℝ) :
    multiNorm Ω s δ f ≤ orderedAt C Ω s δ f ∧
    orderedAt C Ω s δ f ≤ ENNReal.ofReal (Real.sqrt s.factorial) * multiNorm Ω s δ f :=
  ordered_comparison hf δ Extension.Classical.p_continuous.measurable

end Ordered

end Curvature.Weighted
