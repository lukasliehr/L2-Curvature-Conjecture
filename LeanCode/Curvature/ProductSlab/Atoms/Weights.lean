import Curvature.ProductSlab.Atoms.Partition
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Square-summable band masses and geometric weights

Lemma `st:fd163-1:weights`. The factors of the partition lie in `[0,1]` with sum one, so the squares
of the band masses sum to at most `‖λ²f‖₂²`. The weights `2^{-δ|m|}` sum over the integers to at
most `G_δ = 2/(1-2^{-δ})`. Cauchy-Schwarz gives the linear bound, and the Schur test with this bound
for all rows and columns gives the bilinear bound. Hence both series converge unconditionally.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)

section Masses

variable (ψ : Partition) {f : Space → ℂ}

theorem Partition.sum_square_le (E : Finset ℤ) {ξ : Space} (hξ : ξ ≠ 0) :
    ∑ p ∈ E, ‖ψ.piece f p ξ‖ₑ ^ 2 ≤ ‖f ξ‖ₑ ^ 2 := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h₁ (p : ℤ) : 0 ≤ ψ.scaled p ‖ξ‖ ∧ ψ.scaled p ‖ξ‖ ≤ 1 := ψ.scaled_range hr.le
  have h₂ : ∑ p ∈ E, ψ.scaled p ‖ξ‖ ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun p _ => by
      rw [sq]
      exact mul_le_of_le_one_left (h₁ p).1 (h₁ p).2).trans
        (sum_le_hasSum E (fun p _ => (h₁ p).1) (ψ.sum ‖ξ‖ hr))
  have h₃ (p : ℤ) : ‖ψ.piece f p ξ‖ₑ ^ 2 =
      ENNReal.ofReal (ψ.scaled p ‖ξ‖ ^ 2) * ‖f ξ‖ₑ ^ 2 := by
    rw [piece,enorm_mul,mul_pow,ENNReal.ofReal_pow (h₁ p).1]
    congr 2
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (h₁ p).1]
  simp only [h₃]
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg fun p _ => sq_nonneg _]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr h₂)

/-- The squares of the norms of the bands sum to at most `‖f‖₂²`. -/
theorem Partition.sum_piece_le (h : AEStronglyMeasurable f volume) :
    ∑' p, eLpNorm (ψ.piece f p) 2 volume ^ 2 ≤ eLpNorm f 2 volume ^ 2 := by
  have hs (g : Space → ℂ) : eLpNorm g 2 volume ^ 2 = ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure Space)) (f := g) (p := 2)
      two_ne_zero
    simpa using h
  have hm (p : ℤ) : AEMeasurable (fun ξ => ‖ψ.piece f p ξ‖ₑ ^ 2) volume :=
    (ψ.scaled_continuous.aestronglyMeasurable.mul h).enorm.pow_const 2
  refine ENNReal.summable.tsum_le_of_sum_le fun E => ?_
  simp only [hs]
  rw [← lintegral_finsetSum' _ fun p _ => hm p]
  exact lintegral_mono_ae ((Measure.ae_ne volume (0 : Space)).mono fun ξ hξ =>
    ψ.sum_square_le E hξ)

/-- The same bound for the weighted bands `λ^jf_p`. -/
theorem Partition.sum_power_le (j : ℕ)
    (h : AEStronglyMeasurable (fun ξ => ((‖ξ‖ ^ j : ℝ) : ℂ) * f ξ) volume) :
    ∑' p, eLpNorm (fun ξ => ((‖ξ‖ ^ j : ℝ) : ℂ) * ψ.piece f p ξ) 2 volume ^ 2 ≤
      eLpNorm (fun ξ => ((‖ξ‖ ^ j : ℝ) : ℂ) * f ξ) 2 volume ^ 2 := by
  have he (p : ℤ) : (fun ξ => ((‖ξ‖ ^ j : ℝ) : ℂ) * ψ.piece f p ξ) =
      ψ.piece (fun ξ => ((‖ξ‖ ^ j : ℝ) : ℂ) * f ξ) p := funext fun ξ => mul_left_comm _ _ _
  simp only [he]
  exact ψ.sum_piece_le h

/-- The squares of the band masses sum to at most `‖λ²f‖₂²`. -/
theorem Partition.sum_mass_le (h : AEStronglyMeasurable (weighted f) volume) :
    ∑' p, ψ.mass f p ^ 2 ≤ eLpNorm (weighted f) 2 volume ^ 2 := ψ.sum_power_le 2 h

end Masses

section Geometric

/-- The constant `G_δ = 2/(1-2^{-δ})`. -/
def geometric (δ : ℝ) : ℝ := 2 / (1 - 2 ^ (-δ))

/-- The weight `2^{-δ|m|}`. -/
def decayWeight (δ : ℝ) (m : ℤ) : ℝ := 2 ^ (-(δ * |(m:ℝ)|))

theorem decayWeight_pos (δ : ℝ) (m : ℤ) : 0 < decayWeight δ m := Real.rpow_pos_of_pos two_pos _

theorem ratio_mem {δ : ℝ} (hδ : 0 < δ) : (0:ℝ) < 2 ^ (-δ) ∧ (2:ℝ) ^ (-δ) < 1 :=
  ⟨Real.rpow_pos_of_pos two_pos _,Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ)⟩

theorem geometric_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ geometric δ :=
  div_nonneg zero_le_two (sub_nonneg.mpr (ratio_mem hδ).2.le)

/-- The weights are summable over the integers with sum at most `G_δ`. -/
theorem sum_decay {δ : ℝ} (hδ : 0 < δ) :
    Summable (decayWeight δ) ∧ ∑' m, decayWeight δ m ≤ geometric δ := by
  obtain ⟨h₀,h₁⟩ := ratio_mem hδ
  have hr (m : ℤ) (n : ℕ) (h : |(m:ℝ)| = n) : decayWeight δ m = ((2:ℝ) ^ (-δ)) ^ n := by
    rw [decayWeight,h,← neg_mul,Real.rpow_mul zero_le_two,Real.rpow_natCast]
  have s₁ : HasSum (fun n : ℕ => decayWeight δ n) (1 - 2 ^ (-δ))⁻¹ := by
    refine (hasSum_geometric_of_lt_one h₀.le h₁).congr_fun fun n => ?_
    exact hr n n (by rw [Int.cast_natCast,Nat.abs_cast])
  have s₂ : HasSum (fun n : ℕ => decayWeight δ (-(n + 1 : ℤ)))
      (2 ^ (-δ) * (1 - 2 ^ (-δ))⁻¹) := by
    refine ((hasSum_geometric_of_lt_one h₀.le h₁).mul_left (2 ^ (-δ))).congr_fun fun n => ?_
    rw [hr _ (n+1) (by push_cast; rw [abs_neg,abs_of_nonneg (by positivity)]),pow_succ']
  have s := s₁.of_nat_of_neg_add_one s₂
  refine ⟨s.summable,s.tsum_eq.trans_le ?_⟩
  have hp : 0 < 1 - (2:ℝ) ^ (-δ) := sub_pos.mpr h₁
  rw [geometric,div_eq_mul_inv]
  have := inv_pos.mpr hp
  nlinarith

theorem sum_decay_sub {δ : ℝ} (hδ : 0 < δ) (p : ℤ) (E : Finset ℤ) :
    ∑ q ∈ E, decayWeight δ (p - q) ≤ geometric δ := by
  obtain ⟨h₁,h₂⟩ := sum_decay hδ
  have hs : Summable fun q => decayWeight δ (p - q) := (Equiv.subLeft p).summable_iff.mpr h₁
  have ht : ∑' q, decayWeight δ (p - q) = ∑' m, decayWeight δ m := (Equiv.subLeft p).tsum_eq _
  exact (hs.sum_le_tsum E fun q _ => (decayWeight_pos _ _).le).trans (ht.trans_le h₂)

theorem decayWeight_neg (δ : ℝ) (m : ℤ) : decayWeight δ (-m) = decayWeight δ m := by
  rw [decayWeight,decayWeight,Int.cast_neg,abs_neg]

end Geometric

section Sums

variable {b c : ℤ → ℝ} {B C : ℝ}

/-- The linear bound for finite sums with `∑b² ≤ B²`. -/
theorem linear_sum (hB : 0 ≤ B) (hb : ∀ E : Finset ℤ, ∑ p ∈ E, b p ^ 2 ≤ B ^ 2) (E : Finset ℤ) :
    ∑ p ∈ E, decayWeight (1/14) p * b p ≤ √(geometric (1/7)) * B := by
  have h₀ := geometric_nonneg (δ := 1/7) (by norm_num)
  have hw (p : ℤ) : decayWeight (1/14) p ^ 2 = decayWeight (1/7) p := by
    rw [decayWeight,decayWeight,← Real.rpow_natCast,← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  have hs := sum_decay (δ := 1/7) (by norm_num)
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) hB) |>.2
  refine (Finset.sum_mul_sq_le_sq_mul_sq E _ _).trans ?_
  rw [mul_pow,Real.sq_sqrt h₀]
  refine mul_le_mul ?_ (hb E) (Finset.sum_nonneg fun p _ => sq_nonneg _) h₀
  simp only [hw]
  exact (hs.1.sum_le_tsum E fun p _ => (decayWeight_pos _ _).le).trans hs.2

/-- The bilinear bound for finite rectangles with `∑b² ≤ B²` and `∑c² ≤ C²`. -/
theorem bilinear_sum (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : ∀ E : Finset ℤ, ∑ p ∈ E, b p ^ 2 ≤ B ^ 2)
    (hc : ∀ E : Finset ℤ, ∑ p ∈ E, c p ^ 2 ≤ C ^ 2) (E E' : Finset ℤ) :
    ∑ z ∈ E ×ˢ E', decayWeight (1/4) (z.1 - z.2) * b z.1 * c z.2 ≤ geometric (1/4) * B * C := by
  have hδ : (0:ℝ) < 1/4 := by norm_num
  have h₀ := geometric_nonneg hδ
  let κ : ℤ × ℤ → ℝ := fun z => decayWeight (1/4) (z.1 - z.2)
  have hκ (z : ℤ × ℤ) : 0 ≤ κ z := (decayWeight_pos _ _).le
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (mul_nonneg h₀ hB) hC) |>.2
  have h₁ : ∑ z ∈ E ×ˢ E', κ z * b z.1 * c z.2 =
      ∑ z ∈ E ×ˢ E', (√(κ z) * b z.1) * (√(κ z) * c z.2) :=
    Finset.sum_congr rfl fun z _ => by
      have h := Real.mul_self_sqrt (hκ z)
      linear_combination -(b z.1 * c z.2) * h
  have h₂ : ∑ z ∈ E ×ˢ E', (√(κ z) * b z.1) ^ 2 ≤ geometric (1/4) * B ^ 2 := by
    simp only [mul_pow,Real.sq_sqrt (hκ _)]
    rw [Finset.sum_product]
    refine le_trans (Finset.sum_le_sum (g := fun p => geometric (1/4) * b p ^ 2) fun p _ => ?_) ?_
    · change ∑ q ∈ E', decayWeight (1/4) (p - q) * b p ^ 2 ≤ _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_decay_sub hδ p E') (sq_nonneg _)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb E) h₀
  have h₃ : ∑ z ∈ E ×ˢ E', (√(κ z) * c z.2) ^ 2 ≤ geometric (1/4) * C ^ 2 := by
    simp only [mul_pow,Real.sq_sqrt (hκ _)]
    rw [Finset.sum_product_right]
    refine le_trans (Finset.sum_le_sum (g := fun q => geometric (1/4) * c q ^ 2) fun q _ => ?_) ?_
    · change ∑ p ∈ E, decayWeight (1/4) (p - q) * c q ^ 2 ≤ _
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (sum_decay_sub hδ q E))
        (sq_nonneg _)
      exact Finset.sum_congr rfl fun p _ => by rw [← decayWeight_neg,neg_sub]
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hc E') h₀
  change (∑ z ∈ E ×ˢ E', κ z * b z.1 * c z.2) ^ 2 ≤ _
  rw [h₁]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine (mul_le_mul h₂ h₃ (Finset.sum_nonneg fun z _ => sq_nonneg _)
    (mul_nonneg h₀ (sq_nonneg _))).trans (le_of_eq ?_)
  ring

/-- Nonnegative terms with bounded finite rectangles are summable over all pairs. -/
theorem summable_pairs {g : ℤ × ℤ → ℝ} {A : ℝ} (hg : ∀ z, 0 ≤ g z)
    (h : ∀ E E' : Finset ℤ, ∑ z ∈ E ×ˢ E', g z ≤ A) : Summable g ∧ ∑' z, g z ≤ A := by
  classical
  have h' (E : Finset (ℤ × ℤ)) : ∑ z ∈ E, g z ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg (t := E.image Prod.fst ×ˢ E.image Prod.snd)
      (fun z hz => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,
        Finset.mem_image_of_mem _ hz⟩) fun z _ _ => hg z).trans (h _ _)
  exact ⟨summable_of_sum_le hg h',Real.tsum_le_of_sum_le hg h'⟩

end Sums

section Statement

theorem lp_square (b : lp (fun _ : ℤ => ℝ) 2) (E : Finset ℤ) : ∑ p ∈ E, b p ^ 2 ≤ ‖b‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) b E
  simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_eq_abs,sq_abs] using h

/-- **Lemma** `st:fd163-1:weights`. The band masses are square summable with
`‖b‖_{ℓ²} ≤ ‖λ²f‖₂`, the weights have `∑ₘ2^{-δ|m|} ≤ G_δ`, and the linear and the bilinear sums over
finite sets are at most `G_{1/7}^{1/2}‖b‖` and `G_{1/4}‖b‖‖b'‖`. The full series converge
unconditionally with the same bounds. -/
theorem band_weights (ψ : Partition) :
    (∀ f : Space → ℂ, MemLp (weighted f) 2 volume →
      ∃ b : lp (fun _ : ℤ => ℝ) 2, (∀ p, b p = (ψ.mass f p).toReal) ∧
        ‖b‖ ≤ (eLpNorm (weighted f) 2 volume).toReal) ∧
    (∀ δ : ℝ, 0 < δ → Summable (fun m : ℤ => (2:ℝ) ^ (-(δ * |(m:ℝ)|))) ∧
      ∑' m : ℤ, (2:ℝ) ^ (-(δ * |(m:ℝ)|)) ≤ geometric δ) ∧
    ∀ b b' : lp (fun _ : ℤ => ℝ) 2, (∀ p, 0 ≤ b p) → (∀ p, 0 ≤ b' p) →
      (∀ E : Finset ℤ, ∑ p ∈ E, (2:ℝ) ^ (-(1/14 * |(p:ℝ)|)) * b p ≤ √(geometric (1/7)) * ‖b‖) ∧
      (∀ E E' : Finset ℤ, ∑ z ∈ E ×ˢ E',
        (2:ℝ) ^ (-(1/4 * |((z.1 - z.2 : ℤ) : ℝ)|)) * b z.1 * b' z.2 ≤
          geometric (1/4) * ‖b‖ * ‖b'‖) ∧
      (Summable fun p : ℤ => (2:ℝ) ^ (-(1/14 * |(p:ℝ)|)) * b p) ∧
      Summable fun z : ℤ × ℤ => (2:ℝ) ^ (-(1/4 * |((z.1 - z.2 : ℤ) : ℝ)|)) * b z.1 * b' z.2 := by
  refine ⟨fun f hf => ?_,fun δ hδ => sum_decay hδ,fun b b' hb hb' => ?_⟩
  · have hm (p : ℤ) : ψ.mass f p ≠ ⊤ := (ψ.mass_lt hf).ne
    have hs := ψ.sum_mass_le hf.1
    have hE (E : Finset ℤ) : ∑ p ∈ E, (ψ.mass f p).toReal ^ 2 ≤
        (eLpNorm (weighted f) 2 volume).toReal ^ 2 := by
      have h := ENNReal.toReal_mono (ENNReal.pow_ne_top hf.2.ne)
        ((ENNReal.sum_le_tsum E).trans hs)
      rw [ENNReal.toReal_sum fun p _ => ENNReal.pow_ne_top (hm p),ENNReal.toReal_pow] at h
      simpa only [ENNReal.toReal_pow] using h
    have hc (p : ℤ) : ‖(ψ.mass f p).toReal‖ ^ (2:ℝ≥0∞).toReal = (ψ.mass f p).toReal ^ 2 := by
      rw [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hb : Memℓp (fun p : ℤ => (ψ.mass f p).toReal) 2 := by
      refine memℓp_gen' (C := (eLpNorm (weighted f) 2 volume).toReal ^ 2) fun E => ?_
      simp only [hc]
      exact hE E
    refine ⟨⟨_,hb⟩,fun p => rfl,?_⟩
    refine lp.norm_le_of_forall_sum_le (by norm_num) ENNReal.toReal_nonneg fun E => ?_
    rw [show (2:ℝ≥0∞).toReal = 2 by simp,Real.rpow_ofNat]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (hE E)
    rw [Real.rpow_ofNat,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  · have h₁ := linear_sum (norm_nonneg b) (lp_square b)
    have h₂ := bilinear_sum (norm_nonneg b) (norm_nonneg b') (lp_square b) (lp_square b')
    refine ⟨h₁,h₂,summable_of_sum_le (fun p => ?_) h₁,(summable_pairs (fun z => ?_) h₂).1⟩
    · exact mul_nonneg (decayWeight_pos _ _).le (hb p)
    · exact mul_nonneg (mul_nonneg (decayWeight_pos _ _).le (hb _)) (hb' _)

/-- The linear and the bilinear bound for the band masses. -/
theorem mass_weights (ψ : Partition) {f f' : Space → ℂ} (hf : MemLp (weighted f) 2 volume)
    (hf' : MemLp (weighted f') 2 volume) (E E' : Finset ℤ) :
    ∑ p ∈ E, ENNReal.ofReal (2 ^ (-(1/14 * |(p:ℝ)|))) * ψ.mass f p ≤
      ENNReal.ofReal √(geometric (1/7)) * eLpNorm (weighted f) 2 volume ∧
    ∑ z ∈ E ×ˢ E', ENNReal.ofReal (2 ^ (-(1/4 * |((z.1 - z.2 : ℤ) : ℝ)|))) * ψ.mass f z.1 *
      ψ.mass f' z.2 ≤ ENNReal.ofReal (geometric (1/4)) * eLpNorm (weighted f) 2 volume *
        eLpNorm (weighted f') 2 volume := by
  obtain ⟨h₁,-,h₂⟩ := band_weights ψ
  obtain ⟨b,hb,nb⟩ := h₁ f hf
  obtain ⟨c,hc,nc⟩ := h₁ f' hf'
  have b₀ (p : ℤ) : 0 ≤ b p := by rw [hb]; exact ENNReal.toReal_nonneg
  have c₀ (p : ℤ) : 0 ≤ c p := by rw [hc]; exact ENNReal.toReal_nonneg
  obtain ⟨l,m,-,-⟩ := h₂ b c b₀ c₀
  have eb (p : ℤ) : ψ.mass f p = ENNReal.ofReal (b p) := by
    rw [hb,ENNReal.ofReal_toReal (ψ.mass_lt hf).ne]
  have ec (p : ℤ) : ψ.mass f' p = ENNReal.ofReal (c p) := by
    rw [hc,ENNReal.ofReal_toReal (ψ.mass_lt hf').ne]
  have h₀ (r : ℝ) : (0:ℝ) ≤ 2 ^ r := Real.rpow_nonneg zero_le_two r
  have hG := geometric_nonneg (δ := 1/4) (by norm_num)
  rw [← ENNReal.ofReal_toReal hf.2.ne,← ENNReal.ofReal_toReal hf'.2.ne,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul hG,
    ← ENNReal.ofReal_mul (mul_nonneg hG ENNReal.toReal_nonneg)]
  constructor
  · simp only [eb,← ENNReal.ofReal_mul (h₀ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (h₀ _) (b₀ p)]
    exact ENNReal.ofReal_le_ofReal ((l E).trans (mul_le_mul_of_nonneg_left nb (Real.sqrt_nonneg _)))
  · simp only [eb,ec,← ENNReal.ofReal_mul (h₀ _),← ENNReal.ofReal_mul (mul_nonneg (h₀ _) (b₀ _))]
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (mul_nonneg (h₀ _) (b₀ _)) (c₀ _)]
    exact ENNReal.ofReal_le_ofReal ((m E E').trans (mul_le_mul
      (mul_le_mul_of_nonneg_left nb hG) nc (norm_nonneg _) (mul_nonneg hG ENNReal.toReal_nonneg)))

end Statement

end Curvature.ProductSlab.FixedPhase
