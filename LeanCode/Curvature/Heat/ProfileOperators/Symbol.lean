import Curvature.Heat.ProfileOperators.Scalar

/-!
# Integrating the heat symbol in the supremum norm

For `st:heat-b:profile-operators`, form the Bochner integral in the
continuous functions on the compact resolvent interval. Evaluate
on both the finite half-line and the infinite endpoint.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Heat.Profile

variable {N : ℕ} {n ρ : ℝ → ℝ} {a : ℝ}

def kernel (ρ : ℝ → ℝ) (j : ℤ) (s : ℝ) : Symbol := dilate ρ j s • Symbol.heat s

def symbol (ρ : ℝ → ℝ) (j : ℤ) : Symbol := ∫ s in Time, kernel ρ j s

theorem kernel_continuous (h : Profile ρ) (j : ℤ) : ContinuousOn (kernel ρ j) Time := by
  have hc : Continuous (dilate ρ j) :=
    continuous_const.mul (h.smooth.continuous.comp (continuous_const.mul continuous_id))
  exact hc.continuousOn.smul (fun _ hs => (Symbol.continuousAt_heat hs).continuousWithinAt)

theorem kernel_norm (ρ : ℝ → ℝ) (j : ℤ) {s : ℝ} (hs : 0 < s) :
    ‖kernel ρ j s‖ = |dilate ρ j s| := by
  have he : ‖Symbol.heat s‖ = 1 := by
    refine le_antisymm (Symbol.norm_heat_le _) ?_
    have h := (Symbol.norm_le (norm_nonneg _)).mp (le_refl ‖Symbol.heat s‖) 0 le_rfl
    simpa [Symbol.heat_val hs.le le_rfl] using h
  rw [kernel,norm_smul,he,Real.norm_eq_abs,mul_one]

theorem kernel_integrable (h : Profile ρ) (j : ℤ) : IntegrableOn (kernel ρ j) Time := by
  refine (h.dilation j).1.abs.mono'
    ((kernel_continuous h j).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (kernel_norm ρ j hs).le

theorem kernel_mass (h : Profile ρ) (j : ℤ) :
    (∫ s in Time, ‖kernel ρ j s‖) = mass ρ := by
  refine (integral_congr_ae ?_).trans (h.dilation j).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using kernel_norm ρ j hs

theorem symbol_norm (h : Profile ρ) (j : ℤ) : ‖symbol ρ j‖ ≤ mass ρ :=
  (norm_integral_le_integral_norm _).trans_eq (kernel_mass h j)

theorem symbol_val (h : Profile ρ) (j : ℤ) (ha : 0 ≤ a) :
    Symbol.val (symbol ρ j) a = transform ρ (4^(-j)*a) := by
  have h4 : 0 < (4:ℝ)^j := by positivity
  have hi := h.transform_integrable (show 0 ≤ (4:ℝ)^(-j)*a by positivity)
  refine (ContinuousMap.integral_apply (kernel_integrable h j) (Symbol.point a)).trans
    ((integral_congr_ae ?_).trans (time_dilation_on hi h4).2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change Symbol.val (kernel ρ j s) a = _
  rw [kernel,Symbol.val_smul,Symbol.heat_val (le_of_lt hs) ha,dilate,
    smul_eq_mul,mul_assoc]
  have he : (4^j*s)*(4^(-j)*a) = s*a := by
    rw [mul_mul_mul_comm, zpow_neg, mul_inv_cancel₀ h4.ne', one_mul]
  rw [he]

theorem symbol_limit (h : Profile ρ) (j : ℤ) : Symbol.limit (symbol ρ j) = 0 := by
  refine (ContinuousMap.integral_apply (kernel_integrable h j) Symbol.infinity).trans
    ((integral_congr_ae ?_).trans (integral_zero _ _))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change dilate ρ j s * Symbol.limit (Symbol.heat s) = 0
  rw [Symbol.heat_limit hs,mul_zero]

theorem continuous_transform (h : Profile ρ) (j : ℤ) :
    ContinuousOn (fun a : ℝ => transform ρ (4^(-j)*a)) (Ici 0) :=
  (Symbol.continuous_val (symbol ρ j)).continuousOn.congr fun _ ha =>
    (symbol_val h j ha).symm

theorem transform_tendsto (h : Profile ρ) (j : ℤ) :
    Tendsto (fun a : ℝ => transform ρ (4^(-j)*a)) atTop (𝓝 0) := by
  have ht := Symbol.tendsto_val (symbol ρ j)
  rw [symbol_limit h] at ht
  exact ht.congr' ((eventually_ge_atTop 0).mono fun _ ha => symbol_val h j ha)

theorem band_symbol (h : Moments N n) (j : ℤ) :
    symbol (band n) j = symbol n j - symbol n (j-1) := by
  rw [symbol,symbol,symbol,← integral_sub (kernel_integrable h.profile j)
    (kernel_integrable h.profile (j-1))]
  simp only [kernel,difference,sub_smul]

theorem low_val (h : Moments N n) (j : ℤ) (ha : 0 ≤ a) :
    Symbol.val (symbol n j) a = low n (4^(-j)*a) := symbol_val h.profile j ha

theorem high_val (h : Moments N n) (j : ℤ) (ha : 0 ≤ a) :
    Symbol.val (symbol (band n) j) a = high n (4^(-j)*a) := by
  rw [band_symbol h, Symbol.val_sub,low_val h j ha,low_val h (j-1) ha,high,
    show -(j-1) = 1 + (-j) by omega, zpow_add₀ (by norm_num : (4:ℝ) ≠ 0),zpow_one,mul_assoc]

end Curvature.Heat.Profile
