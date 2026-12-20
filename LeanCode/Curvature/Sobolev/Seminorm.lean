import Curvature.Sobolev.Gradient
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The scalar Sobolev norm in terms of coordinate Schwartz seminorms

The estimate of `sc:fourier:hilbert-spaces` (c) retains the dimension-dependent
integral and the precise exponent of `d+1`. Every supremum on the right is
shown bounded before using the real least-upper-bound operation.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real LineDeriv

namespace Curvature.Sobolev

variable {d : ℕ}

/-- The exact spatial constant from Proposition 4.26 (c). -/
def testConstant (d : ℕ) : ℝ :=
  √(∫ x : Domain d, (1 + ‖x‖) ^ (-(2 * (d : ℝ))))

theorem testConstant_integrable [NeZero d] :
    Integrable (fun x : Domain d ↦ (1 + ‖x‖) ^ (-(2 * (d : ℝ)))) := by
  apply integrable_one_add_norm
  rw [finrank_euclideanSpace_fin]
  linarith [show (0 : ℝ) < d by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)]

theorem testConstant_sq (d : ℕ) :
    testConstant d ^ 2 = ∫ x : Domain d, (1 + ‖x‖) ^ (-(2 * (d : ℝ))) :=
  Real.sq_sqrt (integral_nonneg (fun _ ↦ Real.rpow_nonneg (by positivity) _))

/-- The factor on one coordinate derivative. -/
def decaySup (φ : 𝓢(Domain d, ℂ)) : ℝ := ⨆ x, (1 + ‖x‖) ^ d * ‖φ x‖

theorem decaySup_bdd (φ : 𝓢(Domain d, ℂ)) :
    BddAbove (Set.range fun x ↦ (1 + ‖x‖) ^ d * ‖φ x‖) := by
  refine ⟨2 ^ d * (Finset.Iic (d, (0 : ℕ))).sup
    (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2 (E := Domain d) (F := ℂ)) φ, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa only [norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d, 0)) le_rfl le_rfl φ x

theorem decaySup_nonneg (φ : 𝓢(Domain d, ℂ)) : 0 ≤ decaySup φ :=
  le_trans (by positivity) (le_ciSup (decaySup_bdd φ) 0)

theorem l2_le_decaySup [NeZero d] (φ : 𝓢(Domain d, ℂ)) :
    ‖φ.toLp 2‖ ≤ testConstant d * decaySup φ := by
  have hc : 0 ≤ testConstant d := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hc (decaySup_nonneg _))
  rw [l2_norm_sq, mul_pow, testConstant_sq, ← integral_mul_const]
  refine integral_mono_ae (l2_sq_integrable _)
    (testConstant_integrable.mul_const _) ?_
  filter_upwards [φ.coeFn_toLp 2] with x hx
  have h := le_ciSup (decaySup_bdd φ) x
  have ha : 0 < 1 + ‖x‖ := by positivity
  have hb : (1 + ‖x‖) ^ (-(2 * (d : ℝ))) = (((1 + ‖x‖) ^ d) ^ 2)⁻¹ := by
    rw [Real.rpow_neg ha.le, Real.rpow_mul_natCast ha.le, Real.rpow_two, ← pow_mul,
      mul_comm, pow_mul]
  rw [hx, hb, le_inv_mul_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- Coordinate derivatives on Schwartz space satisfy the same exact symbol
formula as their weak classes. -/
theorem fourier_schwartzD (vs : List (Domain d)) (φ : 𝓢(Domain d, ℂ)) (ξ : Domain d) :
    𝓕 (schwartzD vs φ) ξ = symbol vs ξ * 𝓕 φ ξ := by
  induction vs with
  | nil => simp [schwartzD, symbol]
  | cons v vs ih =>
    change 𝓕 (∂_{v} (schwartzD vs φ)) ξ =
      (2 * π * Complex.I * Complex.ofReal (inner ℝ ξ v) * symbol vs ξ) * 𝓕 φ ξ
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul, Complex.real_smul, ih]
    ring

theorem schwartz_weakPartial (α : MultiIndex d) (φ : 𝓢(Domain d, ℂ)) :
    HasWeakPartial ⊤ α (φ.toLp 2) ((schwartzD (coordinateDirections α) φ).toLp 2) := by
  rw [weakPartial_fourier, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (schwartzD (coordinateDirections α) φ) : 𝓢(Domain d, ℂ)).coeFn_toLp 2,
    (𝓕 φ : 𝓢(Domain d, ℂ)).coeFn_toLp 2] with ξ hξ hφ
  rw [hξ, hφ, fourier_schwartzD, symbol_coordinates, smul_eq_mul]

theorem Hs.norm_ofSchwartz_le_integer_sum (k : ℕ) (φ : 𝓢(Domain d, ℂ)) :
    ‖Hs.ofSchwartz k φ‖ ≤ ((d : ℝ) + 1) ^ ((k : ℝ) / 2) *
      ∑ α ∈ indices d k, ‖(schwartzD (coordinateDirections α) φ).toLp 2‖ := by
  let G := fun α : MultiIndex d ↦ (schwartzD (coordinateDirections α) φ).toLp 2
  have hd : ∀ α ∈ indices d k,
      HasWeakPartial ⊤ α (Hs.physical (Nat.cast_nonneg k) (Hs.ofSchwartz k φ)) (G α) := by
    intro α _
    rw [Hs.physical_ofSchwartz]
    exact schwartz_weakPartial α φ
  have hpow : (((d : ℝ) + 1) ^ ((k : ℝ) / 2)) ^ 2 = ((d : ℝ) + 1) ^ k := by
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_two,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, hpow]
  exact (Hs.integer_norm_bounds hd).2.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)) (by positivity))

/-- The explicit scalar test estimate in `sc:fourier:hilbert-spaces` (c).
Here the integer order `k` is already nonnegative. -/
theorem Hs.test_seminorm_bound [NeZero d] (φ : 𝓢(Domain d, ℂ))
    {s : ℝ} {k : ℕ} (hsk : s ≤ k) :
    ‖Hs.ofSchwartz s φ‖ ≤ ((d : ℝ) + 1) ^ ((k : ℝ) / 2) * testConstant d *
      ∑ α ∈ indices d k, ⨆ x : Domain d,
        (1 + ‖x‖) ^ d * ‖directional (coordinateDirections α) φ x‖ := by
  rw [← Hs.lower_ofSchwartz hsk, mul_assoc, Finset.mul_sum]
  apply (Hs.norm_lower_le hsk _).trans
  apply (Hs.norm_ofSchwartz_le_integer_sum k φ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have h := l2_le_decaySup (schwartzD (coordinateDirections α) φ)
  simpa only [decaySup, schwartzD_coe] using h

end Curvature.Sobolev
