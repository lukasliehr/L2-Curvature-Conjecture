import Curvature.Green.LogLapse.Energy.Integral
import Curvature.Measure.FiniteNorms

/-!
# The energy inequality for a cut Hessian

For `st:fd154-2:lapse-gradient`. The norms `X = ‖χ∇²n‖₂` and `W = X + ‖|dn|dχ‖₂` satisfy
`X² ≤ 2XY + D + 2S²Wη²` with `D² ≤ η(SW)³`, by the products `(2,2)`, `(2,6)` and `(6,3,2)`.
For `X > η` each term is at most a multiple of `ηX` plus `X²/2`, hence `X` is bounded by a
multiple of `η` in all cases, with no division by zero for zero data.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.ReferenceLapse

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b : Y → ℝ} {p q r : ℝ≥0∞}

/-- The real value of the extended seminorm. -/
def N (μ : Measure Y) (p : ℝ≥0∞) (f : Y → ℝ) : ℝ := (eLpNorm f p μ).toReal

theorem N_nonneg (f : Y → ℝ) : 0 ≤ N μ p f := ENNReal.toReal_nonneg

theorem N_le {A : ℝ} (hA : 0 ≤ A) (h : eLpNorm a p μ ≤ ENNReal.ofReal A) : N μ p a ≤ A :=
  ENNReal.toReal_le_of_le_ofReal hA h

theorem eLpNorm_eq (ha : MemLp a p μ) : eLpNorm a p μ = ENNReal.ofReal (N μ p a) :=
  (ENNReal.ofReal_toReal ha.2.ne).symm

/-- Hölder for two real functions with finite norms. -/
theorem N_mul (he : p⁻¹ + q⁻¹ = r⁻¹) (ha : MemLp a p μ) (hb : MemLp b q μ) :
    MemLp (fun x => a x * b x) r μ ∧ N μ r (fun x => a x * b x) ≤ N μ p a * N μ q b := by
  obtain ⟨h,hh⟩ := FiniteNorms.product he ha hb
  rw [Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp] at hh
  exact ⟨h,hh⟩

theorem integral_mul_le (he : p⁻¹ + q⁻¹ = 1) (ha : MemLp a p μ) (hb : MemLp b q μ)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) :
    Integrable (fun x => a x * b x) μ ∧ ∫ x, a x * b x ∂μ ≤ N μ p a * N μ q b := by
  have h := FiniteNorms.integral he ha hb (.of_forall ha₀) (.of_forall hb₀)
  rw [Lp.norm_toLp,Lp.norm_toLp] at h
  exact h

theorem N_sq (ha : MemLp a 2 μ) : N μ 2 a ^ 2 = ∫ x, a x ^ 2 ∂μ := by
  rw [N,← ENNReal.toReal_pow,Green.LogLapse.norm_sq_eq ha,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]

/-- The cube of a function in the sixth norm. -/
theorem N_cube (ha : MemLp a 6 μ) (h₀ : ∀ x, 0 ≤ a x) :
    MemLp (fun x => a x ^ 3) 2 μ ∧ N μ 2 (fun x => a x ^ 3) = N μ 6 a ^ 3 := by
  have he : eLpNorm (fun x => ‖a x‖ ^ (3:ℝ)) 2 μ = eLpNorm a 6 μ ^ (3:ℝ) := by
    rw [eLpNorm_norm_rpow a (by norm_num),show (2:ℝ≥0∞) * ENNReal.ofReal 3 = 6 by
      rw [ENNReal.ofReal_ofNat]; norm_num]
  have hf : (fun x => ‖a x‖ ^ (3:ℝ)) = fun x => a x ^ 3 := by
    funext x
    rw [Real.norm_of_nonneg (h₀ x)]
    exact_mod_cast Real.rpow_natCast (a x) 3
  rw [hf] at he
  refine ⟨⟨(ha.1.aemeasurable.pow_const 3).aestronglyMeasurable,?_⟩,?_⟩
  · rw [he]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ha.2.ne
  · rw [N,he,← ENNReal.toReal_rpow]
    exact_mod_cast Real.rpow_natCast (N μ 6 a) 3

/-- The square in the second norm, `‖a²‖₂² ≤ ‖a‖₂‖a‖₆³`. -/
theorem N_square (h₂ : MemLp a 2 μ) (h₆ : MemLp a 6 μ) (h₀ : ∀ x, 0 ≤ a x) :
    MemLp (fun x => a x ^ 2) 2 μ ∧ N μ 2 (fun x => a x ^ 2) ^ 2 ≤ N μ 2 a * N μ 6 a ^ 3 := by
  obtain ⟨h₃,he⟩ := N_cube h₆ h₀
  obtain ⟨hi,hb⟩ := integral_mul_le (by
    rw [← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) h₂ h₃ h₀
    fun x => pow_nonneg (h₀ x) 3
  have hq : (fun x => (a x ^ 2) ^ 2) = fun x => a x * a x ^ 3 := funext fun x => by ring
  have hm : MemLp (fun x => a x ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (h₂.1.aemeasurable.pow_const 2).aestronglyMeasurable).mpr ?_
    rw [hq]
    exact hi
  refine ⟨hm,?_⟩
  rw [N_sq hm,hq,← he]
  exact hb

/-- The third norm between the second and the sixth. -/
theorem N_three (h₂ : MemLp a 2 μ) (h₆ : MemLp a 6 μ) {A : ℝ} (hA : 0 ≤ A) (h₂' : N μ 2 a ≤ A)
    (h₆' : N μ 6 a ≤ A) : MemLp a 3 μ ∧ N μ 3 a ≤ A := by
  obtain ⟨h,hh⟩ := FiniteNorms.interpolation (r := 3) (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by norm_num)
    (by
      refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_div,ENNReal.toReal_div]
      norm_num) h₂ h₆
  rw [Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp] at hh
  refine ⟨h,hh.trans ?_⟩
  refine (mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg h₂' (by norm_num))
    (Real.rpow_le_rpow ENNReal.toReal_nonneg h₆' (by norm_num)) (by positivity)
    (Real.rpow_nonneg hA _)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg hA (by norm_num) (by norm_num)]
  norm_num

/-- Integration of the pointwise inequality, with one term bounded after an integration by parts. -/
theorem integral_combine {F A B C E E' : Y → ℝ} (hF : Integrable F μ) (hA : Integrable A μ)
    (hB : Integrable B μ) (hC : Integrable C μ) (hE : Integrable E μ) (hE' : Integrable E' μ)
    (h : ∀ x, F x ≤ (1/2:ℝ) * A x + (B x + 2 * C x)) (h' : ∀ x, E' x ≤ 4 * E x)
    (hi : (∫ x, A x ∂μ) ≤ ∫ x, E' x ∂μ) :
    (∫ x, F x ∂μ) ≤ 2 * (∫ x, E x ∂μ) + ((∫ x, B x ∂μ) + 2 * ∫ x, C x ∂μ) := by
  have h₁ := integral_mono hF ((hA.const_mul (1/2)).add (hB.add (hC.const_mul 2))) h
  have h₂ := integral_mono hE' (hE.const_mul 4) h'
  have h₃ : (∫ x, ((fun x => (1/2:ℝ) * A x) + (B + fun x => 2 * C x)) x ∂μ) =
      (1/2:ℝ) * (∫ x, A x ∂μ) + ((∫ x, B x ∂μ) + 2 * ∫ x, C x ∂μ) := by
    rw [integral_add' (hA.const_mul (1/2)) (hB.add (hC.const_mul 2)),
      integral_add' hB (hC.const_mul 2),integral_const_mul,integral_const_mul]
  rw [h₃] at h₁
  rw [integral_const_mul] at h₂
  linarith only [h₁,h₂,hi]

/-- The constant in the bound for the cut Hessian. -/
def energyFactor (S L : ℝ) : ℝ := 1 + 4*L + S^3 * (1+L)^3 + 4 * S^2 * (1+L)

/-- The quadratic inequality for the unknown norm. -/
theorem quadratic {S L η W D x : ℝ} (hS : 1 ≤ S) (hL : 0 ≤ L) (hη : η ∈ Icc (0:ℝ) 1)
    (hW : W ≤ x + L*η) (hW₀ : 0 ≤ W) (hD : D^2 ≤ η * (S*W)^3)
    (h : x^2 ≤ 2 * (L*η*x) + D + 2 * (S*W*(S*η)*η)) : x ≤ energyFactor S L * η := by
  obtain ⟨h₀,h₁⟩ := hη
  have hS₀ : 0 < S := by linarith
  rcases le_or_gt x η with hc | hc
  · refine hc.trans (le_mul_of_one_le_left h₀ ?_)
    unfold energyFactor
    have : 0 ≤ 4*L + S^3 * (1+L)^3 + 4 * S^2 * (1+L) := by positivity
    linarith
  have hx₀ : 0 < x := h₀.trans_lt hc
  have hw : W ≤ (1+L) * x := by nlinarith
  set c := S^3 * (1+L)^3 with hcdef
  have hc₀ : 0 ≤ c := by positivity
  have hd : D ≤ x * ((c*η + x)/2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h₂ : (S*W)^3 ≤ c * x^3 := by
      calc
        (S*W)^3 ≤ (S*((1+L)*x))^3 := by gcongr
        _ = c * x^3 := by rw [hcdef]; ring
    calc
      D^2 ≤ η * (c*x^3) := hD.trans (mul_le_mul_of_nonneg_left h₂ h₀)
      _ ≤ (x * ((c*η + x)/2))^2 := by nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (c*η-x))]
  have hq : S*W*(S*η)*η ≤ x * (S^2*(1+L)*η) := by
    have h₃ : S*W*(S*η)*η ≤ S*((1+L)*x)*(S*η)*1 := by gcongr
    exact h₃.trans_eq (by ring)
  have hs : x * x ≤ x * (2*L*η + (c*η+x)/2 + 2*(S^2*(1+L)*η)) := by nlinarith
  have hf := le_of_mul_le_mul_left hs hx₀
  unfold energyFactor
  nlinarith

end Curvature.ReferenceLapse
