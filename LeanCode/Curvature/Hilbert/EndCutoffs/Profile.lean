import Curvature.Hilbert.ControlledAtlas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Curvature.Einstein.Weights.Radial

/-!
# Scalar cutoff profiles

The profile in Lemma 6.23 is arbitrary. Monotonicity suffices for
its range bounds, but the derivative estimate only uses that range,
the two plateaux and smoothness.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

/-- The assumptions on the real function in `st:fm006-2:end-cutoffs`. -/
structure EndProfile (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  range : ∀ s, χ s ∈ Icc (0:ℝ) 1
  one : ∀ s, s ≤ 1 → χ s = 1
  zero : ∀ s, 2 ≤ s → χ s = 0

namespace EndProfile

variable {χ : ℝ → ℝ}

theorem of_antitone (hs : ContDiff ℝ ∞ χ) (hm : Antitone χ)
    (h₁ : ∀ s, s ≤ 1 → χ s = 1) (h₂ : ∀ s, 2 ≤ s → χ s = 0) : EndProfile χ := by
  refine ⟨hs,fun s => ?_,h₁,h₂⟩
  rcases le_total s 1 with h|h
  · rw [h₁ _ h]
    exact right_mem_Icc.mpr zero_le_one
  rcases le_total 2 s with h'|h'
  · rw [h₂ _ h']
    exact left_mem_Icc.mpr zero_le_one
  exact ⟨(h₂ _ le_rfl).symm.trans_le (hm h'),(hm h).trans_eq (h₁ _ le_rfl)⟩

def standard (s : ℝ) := 1 - Real.smoothTransition (s-1)

theorem standard_antitone : Antitone standard :=
  fun _ _ h => sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub h le_rfl)) 1

theorem standard_profile : EndProfile standard := by
  refine of_antitone (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const))) standard_antitone ?_ ?_
  · intro s hs
    rw [standard,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs),sub_zero]
  · intro s hs
    rw [standard,Real.smoothTransition.one_of_one_le (by linarith),sub_self]

def speed (χ : ℝ → ℝ) := sSup (Set.range fun s => |deriv χ s|)

theorem derivative_zero (s : ℝ) (hs : s ∉ Icc (1:ℝ) 2) (h : EndProfile χ) :
    deriv χ s = 0 := by
  rcases not_and_or.mp hs with hl|hr
  · have he : χ =ᶠ[𝓝 s] fun _ => 1 :=
      (isOpen_Iio.eventually_mem (show s ∈ Iio (1:ℝ) from lt_of_not_ge hl)).mono
        fun t ht => h.one t (le_of_lt ht)
    rw [he.deriv_eq,deriv_const]
  have he : χ =ᶠ[𝓝 s] fun _ => 0 :=
    (isOpen_Ioi.eventually_mem (show s ∈ Ioi (2:ℝ) from lt_of_not_ge hr)).mono
      fun t ht => h.zero t (le_of_lt ht)
  rw [he.deriv_eq,deriv_const]

theorem bounded (h : EndProfile χ) : BddAbove (Set.range fun s => |deriv χ s|) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (1:ℝ) 2) (h.smooth.continuous_deriv (by simp)).abs.continuousOn
  refine ⟨max C 0,?_⟩
  rintro _ ⟨s,rfl⟩
  by_cases hs : s ∈ Icc (1:ℝ) 2
  · exact (hC (mem_image_of_mem _ hs)).trans (le_max_left _ _)
  change |deriv χ s| ≤ max C 0
  rw [h.derivative_zero _ hs,abs_zero]
  exact le_max_right _ _

theorem derivative_le (h : EndProfile χ) (s : ℝ) : |deriv χ s| ≤ speed χ :=
  le_csSup h.bounded (mem_range_self s)

theorem speed_nonneg (h : EndProfile χ) : 0 ≤ speed χ :=
  (abs_nonneg _).trans (h.derivative_le 0)

open Einstein.Weights (radial radial_fderiv)

theorem radial_smooth (h : EndProfile χ) (R : ℝ) {y : X} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (radial χ R) y :=
  h.smooth.contDiffAt.comp y ((contDiffAt_norm ℝ hy).div_const R)

theorem radial_derivative (h : EndProfile χ) {R : ℝ} (hR : 0 < R) {y : X} (hy : y ≠ 0) :
    ‖fderiv ℝ (radial χ R) y‖ ≤ speed χ / R := by
  rw [radial_fderiv (h.smooth.differentiable (by simp)) R hy,norm_smul,innerSL_apply_norm,
    Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hR (norm_pos_iff.mpr hy)),← div_div,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]
  exact div_le_div_of_nonneg_right (h.derivative_le _) hR.le

end EndProfile
end Curvature.Hilbert
