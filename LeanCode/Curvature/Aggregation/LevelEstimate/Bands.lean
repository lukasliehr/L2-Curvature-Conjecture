import Curvature.Aggregation.LevelEstimate.Frequency
import Curvature.Aggregation.LevelEstimate.Sum
import Curvature.TransportCap.Squares

/-!
# The level estimate in a Hilbert space

For Lemma `opt:level`. The bounds on the single frequency bands `[2^j,2^{j+1}]` and the finite
Cauchy--Schwarz inequality give the factor `16 √(2π)`. With the sum of the squares of the averaged
pairings this proves the estimate with the constant `32 √(3π) = 16 √(2π) √6` for a bounded
measurable family `W : ℝ → H` and tests `s_j : ℝ → H` of bounded support.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Aggregation.LevelEstimate

open ScalarSmoothing (len len_pos len_succ)
open TransportCap (square_norm)

/-- Hölder's inequality with the exponents two. -/
theorem lintegral_mul_le {X F G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {f : X → F} {g : X → G}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.enorm hg.enorm
  simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat,Pi.mul_apply] using h₁

theorem memLp_two {f : ℝ → ℂ} (hf : Integrable f) {C : ℝ} (hC : ∀ v, ‖f v‖ ≤ C) :
    MemLp f 2 := by
  refine (memLp_two_iff_integrable_sq_norm hf.1).mpr ?_
  simp only [sq]
  exact hf.norm.bdd_mul hf.1.norm (.of_forall fun v => (norm_norm (f v)).trans_le (hC v))

/-- One frequency band. -/
theorem band_pairing (j : ℕ) {q b : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))))
    (hb : Integrable b) (hm : StronglyMeasurable b) {C : ℝ} (hC : ∀ v, ‖b v‖ ≤ C) :
    ‖∫ v : ℝ, (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)), Complex.exp (Complex.I * l * v) * q l) *
        b v‖ₑ ≤ ENNReal.ofReal (16 * √(2 * π)) *
      (eLpNorm q 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) *
        eLpNorm (jump (len (j + 1)) b) 2 volume) := by
  set μ : Measure ℝ := volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))
  have hh := len_pos (j + 1)
  have hq₁ : Integrable q μ := hq.integrable one_le_two
  have hi := avg_integrable hb hm hh
  have hj : Integrable (jump (len (j + 1)) b) :=
    (hi.sub (hi.comp_add_right (len (j + 1)))).smul (2:ℝ)⁻¹
  have hj₂ : MemLp (jump (len (j + 1)) b) 2 volume := by
    refine memLp_two hj (C := C) fun v => ?_
    have h₁ := norm_sub_le (avg (len (j + 1)) b v) (avg (len (j + 1)) b (v + len (j + 1)))
    rw [jump,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [avg_norm_le hh hC v,avg_norm_le hh hC (v + len (j + 1))]
  have h₁ : ∫ v : ℝ, (∫ l, Complex.exp (Complex.I * l * v) * q l ∂μ) * b v =
      ∫ l, q l * trans b l ∂μ := by
    have h₂ : Integrable (Function.uncurry fun v l : ℝ =>
        Complex.exp (Complex.I * l * v) * q l * b v) ((volume : Measure ℝ).prod μ) := by
      have h₃ := hb.mul_prod hq₁
      have hc : Continuous fun z : ℝ × ℝ => Complex.exp (Complex.I * z.2 * z.1) := by fun_prop
      refine (h₃.bdd_mul hc.aestronglyMeasurable
        (.of_forall fun z => (norm_phase z.2 z.1).le)).congr (.of_forall fun z => ?_)
      simp only [Function.uncurry]
      ring
    calc _ = ∫ v : ℝ, ∫ l, Complex.exp (Complex.I * l * v) * q l * b v ∂μ := by
          simp only [integral_mul_const]
      _ = ∫ l, (∫ v : ℝ, Complex.exp (Complex.I * l * v) * q l * b v) ∂μ :=
          integral_integral_swap h₂
      _ = _ := by
          refine integral_congr_ae (.of_forall fun l => ?_)
          dsimp only
          rw [trans,← integral_const_mul]
          refine integral_congr_ae (.of_forall fun v => ?_)
          dsimp only
          ring
  have h₂ : ∀ᵐ l ∂μ, ‖q l * trans b l‖ₑ ≤
      ENNReal.ofReal 16 * (‖q l‖ₑ * ‖trans (jump (len (j + 1)) b) l‖ₑ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
    have hp : (2:ℝ) ^ (j + 1) * len (j + 1) = 1 := mul_inv_cancel₀ (by positivity)
    have hp' : (2:ℝ) ^ j * len (j + 1) = 1 / 2 := by
      rw [pow_succ] at hp
      linarith
    have h₃ := trans_le_jump hb hm hh (l := l)
      (hp'.symm.trans_le (mul_le_mul_of_nonneg_right hl.1 hh.le))
      ((mul_le_mul_of_nonneg_right hl.2 hh.le).trans_eq hp)
    rw [enorm_mul,mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_norm (trans b l),← ofReal_norm (trans (jump (len (j + 1)) b) l),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h₃
  rw [h₁]
  calc _ ≤ ∫⁻ l, ‖q l * trans b l‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ l, ENNReal.ofReal 16 * (‖q l‖ₑ * ‖trans (jump (len (j + 1)) b) l‖ₑ) ∂μ :=
        lintegral_mono_ae h₂
    _ = ENNReal.ofReal 16 * ∫⁻ l, ‖q l‖ₑ * ‖trans (jump (len (j + 1)) b) l‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 16 * (eLpNorm q 2 μ *
          eLpNorm (trans (jump (len (j + 1)) b)) 2 volume) := by
        gcongr
        refine (lintegral_mul_le hq.1 (trans_continuous hj).aestronglyMeasurable).trans ?_
        exact mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
    _ = _ := by
        rw [trans_plancherel hj hj₂,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
        ring

/-- The sum over the bands. -/
theorem bands_pairing (n : ℕ) {q b : ℕ → ℝ → ℂ}
    (hq : ∀ j ≤ n, MemLp (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))))
    (hb : ∀ j ≤ n, Integrable (b j)) (hm : ∀ j ≤ n, StronglyMeasurable (b j))
    (hC : ∀ j ≤ n, ∃ C : ℝ, ∀ v, ‖b j v‖ ≤ C) :
    ‖∑ j ∈ Finset.range (n + 1), ∫ v : ℝ, (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)),
        Complex.exp (Complex.I * l * v) * q j l) * b j v‖ₑ ≤ ENNReal.ofReal (16 * √(2 * π)) *
      (∑ j ∈ Finset.range (n + 1),
        eLpNorm (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) ^ 2) ^ (1 / 2 : ℝ) *
      (∑ j ∈ Finset.range (n + 1), ∫⁻ v, ‖jump (len (j + 1)) (b j) v‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have h₁ (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ‖∫ v : ℝ, (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)), Complex.exp (Complex.I * l * v) * q j l) *
        b j v‖ₑ ≤ ENNReal.ofReal (16 * √(2 * π)) *
          (eLpNorm (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) *
            eLpNorm (jump (len (j + 1)) (b j)) 2 volume) := by
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨C,hC⟩ := hC j hj'
    exact band_pairing j (hq j hj') (hb j hj') (hm j hj') hC
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum h₁).trans ?_)
  rw [← Finset.mul_sum,mul_assoc]
  refine mul_le_mul_right ?_ _
  have h₂ := ENNReal.inner_le_Lp_mul_Lq (Finset.range (n + 1))
    (fun j => eLpNorm (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))))
    (fun j => eLpNorm (jump (len (j + 1)) (b j)) 2 volume) Real.HolderConjugate.two_two
  simpa only [ENNReal.rpow_two,square_norm] using h₂

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : ℝ → H} {E : ℝ} {n : ℕ} {s : ℕ → ℝ → H} {δ : ℕ → ℝ → ℝ≥0∞} {M : ℝ → ℝ≥0∞}

/-- The level estimate for families in a Hilbert space. -/
theorem hilbert_estimate (hE₀ : 0 ≤ E) (hW : StronglyMeasurable W) (hE : ∀ v, ‖W v‖ ≤ E)
    (hs : ∀ j ≤ n, StronglyMeasurable (s j)) (hK : ∀ j ≤ n, ∃ K : ℝ, ∀ v, ‖s j v‖ ≤ K)
    (hR : ∀ j ≤ n, ∃ R : ℝ, ∀ v, R < |v| → s j v = 0)
    (hδ : ∀ j ≤ n, Measurable (δ j)) (hδ' : ∀ j ≤ n, ∫⁻ v, δ j v ≠ ⊤)
    (hd : ∀ j ≤ n, ∀ a b, a ≤ b → b ≤ a + len j →
      ‖s j b - s j a‖ₑ ^ 2 ≤ ENNReal.ofReal (len j) * ∫⁻ w in Ioc a b, δ j w)
    (hM : Measurable M) (hsM : ∀ j ≤ n, ∀ v, ‖s j v‖ₑ ^ 2 ≤ M v) {q : ℕ → ℝ → ℂ}
    (hq : ∀ j ≤ n, MemLp (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))))) :
    ‖∑ j ∈ Finset.range (n + 1), ∫ v : ℝ, (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)),
        Complex.exp (Complex.I * l * v) * q j l) * ⟪s j v,W v⟫_ℂ‖ₑ ≤
      ENNReal.ofReal (32 * √(3 * π) * E) * (∑ j ∈ Finset.range (n + 1),
        eLpNorm (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) ^ 2) ^ (1 / 2 : ℝ) *
      ((∫⁻ v, M v) + ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) * ∫⁻ v, δ j v) ^
        (1 / 2 : ℝ) := by
  have hb (j : ℕ) (hj : j ≤ n) : ∃ C : ℝ, ∀ v, ‖⟪s j v,W v⟫_ℂ‖ ≤ C := by
    obtain ⟨K,hK⟩ := hK j hj
    exact ⟨K * E,fun v => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hK v) (hE v) (norm_nonneg _) ((norm_nonneg _).trans (hK 0)))⟩
  have hm (j : ℕ) (hj : j ≤ n) : StronglyMeasurable fun v => ⟪s j v,W v⟫_ℂ := (hs j hj).inner hW
  have hi (j : ℕ) (hj : j ≤ n) : Integrable fun v => ⟪s j v,W v⟫_ℂ := by
    obtain ⟨C,hC⟩ := hb j hj
    obtain ⟨R,hR⟩ := hR j hj
    have h₁ : IntegrableOn (fun v => ⟪s j v,W v⟫_ℂ) (Icc (-R) R) volume :=
      Measure.integrableOn_of_bounded (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (hm j hj).aestronglyMeasurable (.of_forall hC)
    refine h₁.integrable_of_forall_notMem_eq_zero fun v hv => ?_
    rw [hR v (lt_of_not_ge fun h => hv (abs_le.mp h)),inner_zero_left]
  have h₁ := bands_pairing n hq hi hm hb
  have h₂ := sum_jump_sq hW hE hs hK hδ hδ' hd hM hsM
  refine h₁.trans ?_
  have h₃ : 16 * √(2 * π) * √(6 * E ^ 2) = 32 * √(3 * π) * E := by
    rw [mul_assoc,← Real.sqrt_mul (by positivity),
      show 2 * π * (6 * E ^ 2) = 3 * π * (2 * E) ^ 2 by ring,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  have h₄ : ENNReal.ofReal (6 * E ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal √(6 * E ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),Real.sqrt_eq_rpow]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow h₂ (by norm_num)) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),h₄,← h₃,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * √(2 * π))]
  ring

end Curvature.Aggregation.LevelEstimate
