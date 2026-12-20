import Curvature.Sobolev.HomogeneousConvolution.Dyadic

/-!
# Uniform Fourier bounds for the top derivatives

The difference of consecutive values of `t/(1+t)` at dyadic scales
dominates `t/(2(1+t)²)`. This permits a single telescoping estimate,
including the zero frequency, in place of splitting into two series.
-/

noncomputable section

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Real SchwartzMap Topology ContDiff

namespace Curvature.Extension.Radial.Dyadic

open Sobolev

variable {K : X → ℂ} {d : ℕ} {γ : MultiIndex 3}

theorem fourier_piece (hK : Homogeneous ((d : ℤ)-3) K) (h0 : K 0 = 0) (n : ℤ) (ξ : X) :
    𝓕 (piece K n) ξ = (scale n ^ d) • 𝓕 (shell K) (scale n • ξ) := by
  let s := scale n
  let g := fun y : X ↦ kernel (-2 * π) y (s • ξ) • shell K y
  have hs : 0 < s := scale_pos _
  have he (x : X) : kernel (-2 * π) x ξ • piece K n x =
      (s ^ ((d : ℤ)-3)) • g (s⁻¹ • x) := by
    have hh : kernel (-2 * π) (s⁻¹ • x) (s • ξ) = kernel (-2 * π) x ξ := by
      rw [kernel, kernel, real_inner_smul_left, real_inner_smul_right,
        inv_mul_cancel_left₀ hs.ne']
    rw [piece_eq hK h0]
    unfold g
    rw [hh, smul_comm]
  rw [fourier_integral, fourier_integral]
  simp_rw [he]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume g hs.le,
    finrank_euclideanSpace_fin, smul_smul, zpow_sub₀ hs.ne', zpow_natCast,
    zpow_ofNat, div_mul_cancel₀ _ (by positivity)]

theorem symbol_scale (hγ : ∑ j, γ j = d) (s : ℝ) (ξ : X) :
    multiSymbol γ (s • ξ) = (s ^ d) • multiSymbol γ ξ := by
  rw [multiSymbol, multiSymbol, Complex.real_smul, Complex.ofReal_pow, ← hγ,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← mul_pow]
  congr 1
  ring

theorem symbol_bound (hγ : ∑ j, γ j = d) (ξ : X) :
    ‖multiSymbol γ ξ‖ ≤ (2 * π) ^ d * ‖ξ‖ ^ d := by
  rw [← mul_pow, ← hγ, ← Finset.prod_pow_eq_pow_sum, multiSymbol, norm_prod]
  refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ j) (by positivity)

/-- The top-order multiplier of a single annular piece. -/
def term (K : X → ℂ) (γ : MultiIndex 3) (ξ : X) (n : ℤ) :=
  multiSymbol γ (scale n • ξ) * 𝓕 (shell K) (scale n • ξ)

def multiplier (K : X → ℂ) (γ : MultiIndex 3) (N : ℕ) (ξ : X) :=
  multiSymbol γ ξ * 𝓕 (trunc K N) ξ

theorem multiplier_eq (hK : Homogeneous ((d : ℤ)-3) K) (h0 : K 0 = 0)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (hγ : ∑ j, γ j = d)
    (N : ℕ) (ξ : X) :
    multiplier K γ N ξ = ∑ n ∈ scales N, term K γ ξ n := by
  have he : 𝓕 (trunc K N) ξ = ∑ n ∈ scales N, 𝓕 (piece K n) ξ := by
    simp_rw [fourier_integral, trunc_sum, Finset.smul_sum]
    exact integral_finsetSum _ fun i _ ↦ integrable_kernel_smul (piece_integrable hc i) _ _
  rw [multiplier, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [term, fourier_piece hK h0, symbol_scale hγ, Complex.real_smul, Complex.real_smul]
  ring

private theorem decay (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : X, (1 + ‖ξ‖) ^ (d+1) * ‖𝓕 (shell K) ξ‖ ≤ B := by
  let H : 𝓢(X, ℂ) := (packet_compact K one_pos (by norm_num : (0 : ℝ) < 1 / 2)).toSchwartzMap
    (packet_smooth hc one_pos (by norm_num))
  let m := ((d+1, 0) : ℕ × ℕ)
  let B := 2 ^ m.1 * (Finset.Iic m).sup (fun i ↦ SchwartzMap.seminorm ℂ i.1 i.2) (𝓕 H)
  refine ⟨max B 0, le_max_right _ _, fun ξ ↦ le_trans ?_ (le_max_left _ _)⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := m) (k := d+1) (n := 0)
    le_rfl le_rfl (𝓕 H) ξ
  rw [norm_iteratedFDeriv_zero, SchwartzMap.fourier_coe] at h
  exact h

private def profile (t : ℝ) := t / (1 + t)

private theorem profile_estimate {t : ℝ} (ht : 0 ≤ t) (hd : 1 ≤ d) :
    t ^ d ≤ 2 * (profile t - profile (t / 2)) * (1 + t) ^ (d+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  calc
    _ ≤ t * (1+t)^m := by
      rw [pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (by linarith) _) ht
    _ ≤ _ := by
      rw [show 1 + m + 1 = 2 + m by omega, pow_add, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold profile
      field_simp
      nlinarith [sq_nonneg t]

private theorem profile_mono {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ profile t - profile (t / 2) := by
  unfold profile
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem scale_prev_norm (n : ℤ) (ξ : X) :
    ‖scale (n-1) • ξ‖ = ‖scale n • ξ‖ / 2 := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (scale_pos _).le,
    Real.norm_of_nonneg (scale_pos _).le, scale, scale, zpow_sub₀ (by norm_num), zpow_one]
  ring

/-- A common bound for every top-order multi-index and every finite
set of scales, independent of the frequency. -/
theorem sum_norm_bound (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : MultiIndex 3, (∑ j, γ j) = d →
      ∀ ξ : X, ∀ I : Finset ℤ, ∑ n ∈ I, ‖term K γ ξ n‖ ≤ C := by
  obtain ⟨B,hB,h⟩ := decay hc d
  let C := (2 * π) ^ d * (2 * B)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun γ hγ ξ I ↦ ?_⟩
  let g := fun n ↦ profile ‖scale n • ξ‖
  have he (n : ℤ) : ‖term K γ ξ n‖ ≤ C * (g n - g (n - 1)) := by
    let x := scale n • ξ
    unfold g
    rw [scale_prev_norm, term, norm_mul]
    have hp := profile_mono (norm_nonneg x)
    calc
      _ ≤ ((2 * π) ^ d * ‖x‖ ^ d) * ‖𝓕 (shell K) x‖ :=
        mul_le_mul_of_nonneg_right (symbol_bound hγ x) (norm_nonneg _)
      _ ≤ ((2 * π) ^ d * (2 * (profile ‖x‖ - profile (‖x‖ / 2)) *
            (1 + ‖x‖) ^ (d+1))) * ‖𝓕 (shell K) x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (profile_estimate (norm_nonneg x) hd) (by positivity))
          (norm_nonneg _)
      _ = ((2 * π) ^ d * (2 * (profile ‖x‖ - profile (‖x‖ / 2)))) *
            ((1 + ‖x‖) ^ (d+1) * ‖𝓕 (shell K) x‖) := by ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (h x) (by positivity)).trans_eq
        unfold C x
        ring
  obtain ⟨N,hN⟩ := (scales_tendsto.eventually (eventually_ge_atTop I)).exists
  apply (Finset.sum_le_sum_of_subset_of_nonneg (show I ⊆ scales N from hN)
    (fun _ _ _ ↦ norm_nonneg _)).trans
  apply (Finset.sum_le_sum (s := scales N) (fun n _ ↦ he n)).trans
  rw [← Finset.mul_sum, telescope]
  apply mul_le_of_le_one_right hC
  apply le_trans (sub_le_self _ (by unfold g profile; positivity))
  exact (div_le_one (by positivity : 0 < 1 + ‖scale N • ξ‖)).mpr
    (le_add_of_nonneg_left zero_le_one)

theorem multiplier_measurable (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (γ : MultiIndex 3) (N : ℕ) : Measurable (multiplier K γ N) := by
  have hf : Continuous (𝓕 (trunc K N)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (trunc_integrable hc N)
  have hs : Continuous (multiSymbol γ) := by
    simpa only [funext (symbol_coordinates γ)] using continuous_symbol (coordinateDirections γ)
  exact (hs.mul hf).measurable

/-- The multipliers converge pointwise and share a single global bound.
The value at the zero frequency is included. -/
theorem multiplier_limit (hK : Homogeneous ((d : ℤ)-3) K) (h0 : K 0 = 0)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : MultiIndex 3, (∑ j, γ j) = d →
      ∃ m : X → ℂ, Measurable m ∧
        (∀ ξ, Tendsto (fun N ↦ multiplier K γ N ξ) atTop (𝓝 (m ξ))) ∧
        (∀ N ξ, ‖multiplier K γ N ξ‖ ≤ C) ∧ (∀ ξ, ‖m ξ‖ ≤ C) := by
  obtain ⟨C,hC,h⟩ := sum_norm_bound hc hd
  refine ⟨C,hC,fun γ hγ ↦ ?_⟩
  let m := fun ξ ↦ ∑' n : ℤ, term K γ ξ n
  have hh (ξ) : Summable (term K γ ξ) :=
    summable_norm_iff.mp (summable_of_sum_le (fun _ ↦ norm_nonneg _) (h γ hγ ξ))
  have ht (ξ) : Tendsto (fun N ↦ multiplier K γ N ξ) atTop (𝓝 (m ξ)) := by
    simp_rw [multiplier_eq hK h0 hc hγ]
    exact (hh ξ).hasSum.comp scales_tendsto
  have hb (N) (ξ) : ‖multiplier K γ N ξ‖ ≤ C := by
    rw [multiplier_eq hK h0 hc hγ]
    exact (norm_sum_le _ _).trans (h γ hγ ξ _)
  have hm := multiplier_measurable hc γ
  refine ⟨m, measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht), ht, hb, fun ξ ↦ ?_⟩
  exact le_of_tendsto (ht ξ).norm (Eventually.of_forall fun N ↦ hb N ξ)

end Curvature.Extension.Radial.Dyadic
