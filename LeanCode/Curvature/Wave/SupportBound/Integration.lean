import Curvature.Wave.SupportBound.Constants
import Curvature.Wave.EnergyBound

/-!
# Scalar integration with the stated Euclidean energy constant

For `st:a3-linear-wave:support-independent`, compare each rate to the
square-root energy inequality. Apply the integrating factor on a closed
prefix. No step divides by the energy or by either data norm.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Wave.SupportBound

variable {d s : ℕ} {T lam Λ M : ℝ}

private theorem lower_energy {u E : ℝ} (hl : 0 < lam) (h : lam * u^2 ≤ 2*E) :
    0 ≤ E ∧ u ≤ Real.sqrt (2 / lam) * Real.sqrt E := by
  have he : 0 ≤ E := by linarith only [h,mul_nonneg hl.le (sq_nonneg u)]
  refine ⟨he,le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt he,div_mul_eq_mul_div,
    le_div_iff₀ hl,mul_comm (u^2)]
  exact h

theorem rate_bound {u U E F G W : ℝ} (hl : 0 < lam) (hM : 0 ≤ M) (hu : 0 ≤ u) (hF : 0 ≤ F)
    (hnorm : U ≤ Multipliers.D d s * u)
    (hG : G ≤ a d s lam M * F + b d s lam M * U)
    (hd : W ≤ K d M * u^2 + u*G) (he : lam * u^2 ≤ 2*E) :
    W ≤ 2 * rate d s lam M * E +
      Real.sqrt (2 / lam) * (a d s lam M * F) * Real.sqrt E := by
  have hd' := zero_le_one.trans (Multipliers.one_le_D d s)
  have hK := K_nonneg d hM
  have hb := b_nonneg d s hl hM
  have ha := a_pos d s hl hM
  have hs : u^2 ≤ 2 / lam * E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm (u^2)]
    exact he
  let c := K d M + Multipliers.D d s * b d s lam M
  have hc : 0 ≤ c := add_nonneg hK (mul_nonneg hd' hb)
  calc
    W ≤ K d M * u^2 + u*(a d s lam M * F + b d s lam M * (Multipliers.D d s * u)) :=
      hd.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (hG.trans (add_le_add_right (mul_le_mul_of_nonneg_left hnorm hb) _)) hu) _)
    _ = c * u^2 + u * (a d s lam M * F) := by unfold c; ring
    _ ≤ c * (2 / lam * E) + (Real.sqrt (2 / lam) * Real.sqrt E) * (a d s lam M * F) :=
      add_le_add (mul_le_mul_of_nonneg_left hs hc)
        (mul_le_mul_of_nonneg_right (lower_energy hl he).2 (mul_nonneg ha.le hF))
    _ = _ := by unfold rate c; ring

private theorem scale_initial {E U : ℝ} (hl : 0 < lam) (hΛ : lam ≤ Λ)
    (hU : 0 ≤ U) (hu : 2 * E ≤ Λ * U^2) :
    Real.sqrt (2 / lam) * Real.sqrt E ≤ Real.sqrt (Λ / lam) * U := by
  have he : E ≤ Λ/2 * U^2 := by linarith only [hu]
  calc
    _ ≤ Real.sqrt (2 / lam) * Real.sqrt (Λ/2 * U^2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity),← mul_assoc,show 2 / lam * (Λ/2) = Λ/lam by ring,
        Real.sqrt_mul (div_nonneg (hl.le.trans hΛ) hl.le),Real.sqrt_sq hU]

private theorem scale_force (hl : 0 < lam) (A : ℝ) :
    Real.sqrt (2 / lam) * (A / Real.sqrt (2 * lam)) = A / lam := by
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
  have hs := Real.sqrt_pos.mpr hl
  have ht := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  field_simp
  rw [Real.sq_sqrt hl.le,mul_comm]

variable {U F u G E W : ℝ → ℝ}

theorem sqrt_energy (hl : 0 < lam) (hM : 0 ≤ M)
    (hF : ∀ t ∈ Icc 0 T, 0 ≤ F t) (hu : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hc : ContinuousOn F (Icc 0 T))
    (hG : ∀ t ∈ Icc 0 T, G t ≤ a d s lam M * F t + b d s lam M * U t)
    (hnorm : ∀ t ∈ Icc 0 T, u t ≤ U t ∧ U t ≤ Multipliers.D d s * u t)
    (hw : ContinuousOn W (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (W t) (Icc 0 T) t)
    (he : ∀ t ∈ Icc 0 T, W t ≤ K d M * u t ^ 2 + u t * G t ∧
      lam * u t ^ 2 ≤ 2 * E t ∧ 2 * E t ≤ Λ * u t ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.sqrt (E t) ≤ Real.exp (rate d s lam M * t) *
      (Real.sqrt (E 0) + (a d s lam M / Real.sqrt (2 * lam)) * ∫ r in (0:ℝ)..t, F r) := by
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h := energy_bound (G := fun r => a d s lam M * F r) ht.1 hl (rate_nonneg d s hl hM)
    (hw.mono hs) (fun r hr => (hd r (hs hr)).mono hs)
    (fun r hr => (lower_energy hl (he r (hs hr)).2.1).1)
    (continuousOn_const.mul (hc.mono hs))
    (fun r hr => mul_nonneg (a_pos d s hl hM).le (hF r (hs hr)))
    (fun r hr => rate_bound hl hM (hu r (hs hr)) (hF r (hs hr)) (hnorm r (hs hr)).2
      (hG r (hs hr)) (he r (hs hr)).1 (he r (hs hr)).2.1)
  rw [intervalIntegral.integral_const_mul,← mul_assoc (1 / _ : ℝ),one_div,inv_mul_eq_div] at h
  exact h

theorem estimate (hT : 0 ≤ T) (hl : 0 < lam) (hΛ : lam ≤ Λ) (hM : 0 ≤ M)
    (hU : ∀ t ∈ Icc 0 T, 0 ≤ U t) (hF : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hu : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hc : ContinuousOn F (Icc 0 T))
    (hG : ∀ t ∈ Icc 0 T, G t ≤ a d s lam M * F t + b d s lam M * U t)
    (hnorm : ∀ t ∈ Icc 0 T, u t ≤ U t ∧ U t ≤ Multipliers.D d s * u t)
    (hE : ∃ W, ContinuousOn W (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt E (W t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, W t ≤ K d M * u t ^ 2 + u t * G t ∧
        lam * u t ^ 2 ≤ 2 * E t ∧ 2 * E t ≤ Λ * u t ^ 2) :
    ∀ t ∈ Icc 0 T, U t ≤ energyConstant d s T lam Λ M * (U 0 + ∫ r in (0:ℝ)..T, F r) := by
  obtain ⟨W,hw,hd,he⟩ := hE
  intro t ht
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hD := zero_le_one.trans (Multipliers.one_le_D d s)
  have hβ := a_pos d s hl hM
  let c := Real.sqrt (2 / lam)
  let A := max (Real.sqrt (Λ / lam)) (a d s lam M / lam)
  let Z := fun t => ∫ r in (0:ℝ)..t, F r
  have hic : Z t ≤ Z T := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hF r (Ioc_subset_Icc_self hr))
    (hc.intervalIntegrable_of_Icc hT)
  have hiz : 0 ≤ Z t := intervalIntegral.integral_nonneg ht.1 fun r hr =>
    hF r (Icc_subset_Icc_right ht.2 hr)
  have hi : c * Real.sqrt (E 0) ≤ A * U 0 :=
    (scale_initial hl hΛ (hU 0 hz) ((he 0 hz).2.2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu 0 hz) (hnorm 0 hz).1 2)
        (hl.le.trans hΛ)))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hU 0 hz))
  have hf : a d s lam M / lam * Z t ≤ A * Z T :=
    mul_le_mul (le_max_right _ _) hic hiz ((div_pos hβ hl).le.trans (le_max_right _ _))
  have hB := sqrt_energy hl hM hF hu hc hG hnorm hw hd he ht
  have hbound : c * (Real.sqrt (E 0) + a d s lam M / Real.sqrt (2 * lam) * Z t)
      ≤ A * (U 0 + Z T) := by
    rw [mul_add,mul_add,← mul_assoc c,show c = _ from rfl,scale_force hl]
    exact add_le_add hi hf
  have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (rate_nonneg d s hl hM))
  rw [energyConstant_eq,mul_assoc _ A,mul_assoc]
  refine (hnorm t ht).2.trans (mul_le_mul_of_nonneg_left ?_ hD)
  calc
    _ ≤ c * Real.sqrt (E t) := (lower_energy hl (he t ht).2.1).2
    _ ≤ c * (Real.exp (rate d s lam M * t) *
        (Real.sqrt (E 0) + a d s lam M / Real.sqrt (2 * lam) * Z t)) :=
      mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
    _ = Real.exp (rate d s lam M * t) * (c *
        (Real.sqrt (E 0) + a d s lam M / Real.sqrt (2 * lam) * Z t)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul hp hbound (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hiz))) (Real.exp_pos _).le

end Curvature.Wave.SupportBound
