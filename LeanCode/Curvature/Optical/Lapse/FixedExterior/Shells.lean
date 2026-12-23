import Curvature.Optical.Lapse.FixedExterior.Spatial
import Mathlib.Data.Int.Log

/-!
# Dyadic shells in the exterior region

Input for `st:lapse:fixed-exterior:bound`. Every point with `|x| > R₀` lies in the shell
`R ≤ |x| < 2R` with `R = 2^j` and `j = ⌊log₂|x|⌋`, and then `R > R₀/2`. A function of size
`L R^{-3/2} E_R` on the shells is square integrable with the constant `(8|B₁|)^{1/2} L A`, where
`A²` bounds the square sum of the envelope.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Angular (Space)

/-- The exterior region of the coordinate space. -/
def outside (R₀ : ℝ) : Set Space := {x | R₀ < ‖x‖}

/-- The dyadic shell `2^j ≤ |x| < 2^{j+1}`. -/
def shell (j : ℤ) : Set Space := {x | (2:ℝ)^j ≤ ‖x‖ ∧ ‖x‖ < 2 * (2:ℝ)^j}

/-- The numbers `E_R` with `R = 2^j ≥ R₀/2`, nonnegative with `∑ E_R² ≤ A²`. -/
structure Envelope (R₀ A : ℝ) (E : ℤ → ℝ) : Prop where
  nonneg : ∀ j : ℤ, R₀/2 ≤ (2:ℝ)^j → 0 ≤ E j
  square : ∀ F : Finset ℤ, (∀ j ∈ F, R₀/2 ≤ (2:ℝ)^j) → ∑ j ∈ F, E j^2 ≤ A^2

variable {R₀ A L : ℝ} {E : ℤ → ℝ} {x : Space} {j : ℤ}

theorem outside_open (R₀ : ℝ) : IsOpen (outside R₀) := isOpen_lt continuous_const continuous_norm

theorem outside_pos (hR₀ : 1 ≤ R₀) (hx : x ∈ outside R₀) : 0 < ‖x‖ :=
  (zero_lt_one.trans_le hR₀).trans hx

theorem shell_measurable (j : ℤ) : MeasurableSet (shell j) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem shell_exists (hx : 0 < ‖x‖) : ∃ j, x ∈ shell j := by
  refine ⟨Int.log 2 ‖x‖,?_,?_⟩
  · exact_mod_cast Int.zpow_log_le_self (R := ℝ) (b := 2) one_lt_two hx
  · have h := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) one_lt_two ‖x‖
    rw [zpow_add_one₀ (by norm_num),mul_comm] at h
    exact_mod_cast h

/-- Each nonzero point lies in exactly one shell. -/
theorem shell_unique {i : ℤ} (hi : x ∈ shell i) (hj : x ∈ shell j) : i = j := by
  have h {k l : ℤ} (hk : x ∈ shell k) (hl : x ∈ shell l) : k ≤ l := by
    have h1 : (2:ℝ)^k < 2^(l+1) := by
      rw [zpow_add_one₀ (by norm_num),mul_comm]
      exact hk.1.trans_lt hl.2
    exact Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ one_lt_two).mp h1)
  exact le_antisymm (h hi hj) (h hj hi)

theorem shell_radius (hx : x ∈ outside R₀) (hj : x ∈ shell j) : R₀/2 ≤ (2:ℝ)^j := by
  have h : R₀ < 2 * (2:ℝ)^j := lt_trans hx hj.2
  linarith

namespace Envelope
variable (h : Envelope R₀ A E)
include h

theorem le (hA : 0 ≤ A) (hj : R₀/2 ≤ (2:ℝ)^j) : E j ≤ A := by
  have h1 := h.square {j} (by simpa using hj)
  rw [Finset.sum_singleton] at h1
  exact (sq_le_sq₀ (h.nonneg j hj) hA).mp h1

/-- The square sum over all shells. -/
theorem total (hL : 0 ≤ L) (V : ℝ≥0∞) :
    ∑' j : ℤ, (if R₀/2 ≤ (2:ℝ)^j then ENNReal.ofReal (L * E j^2) * V else 0) ≤
      ENNReal.ofReal (L * A^2) * V := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← Finset.sum_filter,← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hL (sq_nonneg _),← Finset.mul_sum]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hL)) _
  exact h.square _ fun j hj => (Finset.mem_filter.mp hj).2

/-- The square integral of a function which is controlled on the shells. -/
theorem square_integral {F : Space → ℂ} (hR₀ : 1 ≤ R₀)
    (hF : ∀ j : ℤ, ∀ x ∈ outside R₀, x ∈ shell j →
      ‖F x‖ ≤ L * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j) :
    ∫⁻ x in outside R₀, ‖F x‖ₑ^2 ≤
      ENNReal.ofReal (8 * L^2 * A^2) * volume (ball (0:Space) 1) := by
  have hs : outside R₀ ⊆ ⋃ j, outside R₀ ∩ shell j := fun x hx => by
    obtain ⟨j,hj⟩ := shell_exists (outside_pos hR₀ hx)
    exact mem_iUnion.mpr ⟨j,hx,hj⟩
  refine (lintegral_mono_set hs).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
    (h.total (L := 8 * L^2) (by positivity) (volume (ball (0:Space) 1)))
  split_ifs with hj
  · have hr : 0 < (2:ℝ)^j := by positivity
    have h1 : (((2:ℝ)^j)^(-(3/2:ℝ)))^2 * ((2:ℝ)^j)^3 = 1 := by
      rw [← Real.rpow_natCast (((2:ℝ)^j)^(-(3/2:ℝ))) 2,← Real.rpow_mul hr.le,
        ← Real.rpow_natCast ((2:ℝ)^j) 3,← Real.rpow_add hr]
      norm_num
    calc ∫⁻ x in outside R₀ ∩ shell j, ‖F x‖ₑ^2
        ≤ ∫⁻ _ in outside R₀ ∩ shell j,
            ENNReal.ofReal ((L * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j)^2) := by
          refine setLIntegral_mono' ((outside_open R₀).measurableSet.inter (shell_measurable j))
            fun x hx => ?_
          rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hF j x hx.1 hx.2) 2)
      _ ≤ ENNReal.ofReal ((L * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j)^2) *
            volume (ball (0:Space) (2 * (2:ℝ)^j)) := by
          rw [setLIntegral_const]
          refine mul_le_mul_right (measure_mono fun x hx => ?_) _
          exact mem_ball_zero_iff.mpr hx.2.2
      _ = ENNReal.ofReal (8 * L^2 * E j^2) * volume (ball (0:Space) 1) := by
          rw [Measure.addHaar_ball volume (0:Space) (by positivity : 0 ≤ 2 * (2:ℝ)^j),
            finrank_euclideanSpace_fin,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 2
          calc (L * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j)^2 * (2 * (2:ℝ)^j)^3
              = 8 * L^2 * E j^2 * ((((2:ℝ)^j)^(-(3/2:ℝ)))^2 * ((2:ℝ)^j)^3) := by ring
            _ = 8 * L^2 * E j^2 := by rw [h1,mul_one]
  · have he : outside R₀ ∩ shell j = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hj (shell_radius hx.1 hx.2)
    rw [he,Measure.restrict_empty,lintegral_zero_measure]

end Envelope

/-- The constant `(8|B₁|)^{1/2}` of the shell sum. -/
def shellConstant : ℝ := √(8 * (volume (ball (0:Space) 1)).toReal)

theorem shellConstant_nonneg : 0 ≤ shellConstant := Real.sqrt_nonneg _

theorem Envelope.norm_le (h : Envelope R₀ A E) {F : Space → ℂ} (hR₀ : 1 ≤ R₀) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hF : ∀ j : ℤ, ∀ x ∈ outside R₀, x ∈ shell j →
      ‖F x‖ ≤ L * ((2:ℝ)^j)^(-(3/2:ℝ)) * E j) :
    eLpNorm F 2 (volume.restrict (outside R₀)) ≤
      ENNReal.ofReal (shellConstant * L * A) := by
  have hv : volume (ball (0:Space) 1) ≠ ∞ := measure_ball_lt_top.ne
  have h1 : eLpNorm F 2 (volume.restrict (outside R₀))^2 ≤
      ENNReal.ofReal (shellConstant * L * A)^2 := by
    rw [square_lintegral,← ENNReal.ofReal_pow (by
      have := shellConstant_nonneg
      positivity)]
    refine (h.square_integral hR₀ hF).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_toReal hv,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow,mul_pow,shellConstant,Real.sq_sqrt (by positivity)]
    ring
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h1

end Curvature.Optical.Lapse.FixedExterior
