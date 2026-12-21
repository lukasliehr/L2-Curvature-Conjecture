import Curvature.Sharp.Resolution.Bands
import Curvature.Heat.Bands.Support

/-!
# The plane resolution and enlarged symbols

Definition 23.6(1),(3). Allow enlargement parameter zero as well,
so the original symbol is one specialization of the same formulas.
The identification with the radial heat profile uses squared radius
and does not change the Fourier normalization.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

def low (C : Cutoff) (j : ℕ) (ξ : X) := C.χF ((scale j)⁻¹ • ξ)

def wide (C : Cutoff) (N j : ℕ) (ξ : X) : ℝ :=
  C.χF ((scale N * scale j)⁻¹ • ξ) -
    if j = 0 then 0 else C.χF ((scale (N+1) / scale j) • ξ)

def p (C : Cutoff) (j : ℕ) := wide C 0 j

variable (C : Cutoff) {j N : ℕ} {ξ : X}

theorem cutoff_range (ξ : X) : C.χF ξ ∈ Icc (0:ℝ) 1 := by
  rw [C.radial_eq]
  exact C.range (norm_nonneg ξ)

private theorem smooth_scaled (r : ℝ) : ContDiff ℝ ∞ (fun ξ : X => C.χF (r • ξ)) :=
  C.smooth.comp (show ContDiff ℝ ∞ (fun ξ : X => r • ξ) from by fun_prop)

theorem low_smooth (j : ℕ) : ContDiff ℝ ∞ (low C j) :=
  smooth_scaled C _

theorem wide_smooth (N j : ℕ) : ContDiff ℝ ∞ (wide C N j) := by
  unfold wide
  split_ifs
  · exact (smooth_scaled C _).sub contDiff_const
  · exact (smooth_scaled C _).sub
      (smooth_scaled C _)

theorem p_smooth (j : ℕ) : ContDiff ℝ ∞ (p C j) := wide_smooth C 0 j

theorem cutoff_neg (ξ : X) : C.χF (-ξ) = C.χF ξ := by
  rw [C.radial_eq,C.radial_eq ξ,norm_neg]

@[simp] theorem low_neg (j : ℕ) (ξ : X) : low C j (-ξ) = low C j ξ := by
  simp only [low,smul_neg,cutoff_neg]

@[simp] theorem wide_neg (N j : ℕ) (ξ : X) : wide C N j (-ξ) = wide C N j ξ := by
  simp only [wide,smul_neg,cutoff_neg]

@[simp] theorem p_neg (j : ℕ) (ξ : X) : p C j (-ξ) = p C j ξ := wide_neg C 0 j ξ

theorem wide_zero (N : ℕ) (ξ : X) : wide C N 0 ξ = low C N ξ := by
  simp [wide,low]

theorem wide_pos (N : ℕ) (hj : 0 < j) (ξ : X) :
    wide C N j ξ = wide C N 1 ((2 / scale j) • ξ) := by
  have ha := scale_pos N
  have hb := scale_pos j
  simp only [wide,hj.ne',one_ne_zero,if_false,scale_one,smul_smul]
  rw [show (scale N * 2)⁻¹ * (2 / scale j) = (scale N * scale j)⁻¹ by field_simp,
    show scale (N+1) / 2 * (2 / scale j) = scale (N+1) / scale j by field_simp]

theorem p_zero (ξ : X) : p C 0 ξ = C.χF ξ := by simp [p,wide_zero,low]

theorem p_pos (hj : 0 < j) (ξ : X) :
    p C j ξ = C.χF ((scale j)⁻¹ • ξ) - C.χF ((2:ℝ) • ((scale j)⁻¹ • ξ)) := by
  simp [p,wide,hj.ne',div_eq_mul_inv,← smul_smul, two_smul]

theorem p_succ (j : ℕ) (ξ : X) : p C (j+1) ξ = low C (j+1) ξ - low C j ξ := by
  simp only [p,wide,Nat.succ_ne_zero,if_false,scale_zero,zero_add,scale_one,one_mul,low]
  have hp := scale_pos j
  rw [scale_succ,show 2 / (2 * scale j) = (scale j)⁻¹ by field_simp]

theorem low_eq (j : ℕ) (ξ : X) : low C j ξ = C.low j (‖ξ‖^2) := by
  rw [low,C.radial_eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos j).le)]
  simp [Heat.Bands.Cutoff.low,Heat.Bands.Cutoff.scaled,Real.sqrt_sq (norm_nonneg ξ),
    scale,div_eq_inv_mul]

theorem p_eq (j : ℕ) (ξ : X) : p C j ξ = C.ψ j (‖ξ‖^2) := by
  cases j with
  | zero =>
    rw [Heat.Bands.Cutoff.ψ,← low_eq,p_zero]
    simp [low]
  | succ j => rw [p_succ,low_eq,low_eq,Heat.Bands.Cutoff.ψ]

theorem telescope (J : ℕ) (ξ : X) :
    ∑ j ∈ Finset.range (J+1), p C j ξ = low C J ξ := by
  simp only [p_eq,low_eq,C.telescope]

theorem low_range (j : ℕ) (ξ : X) : low C j ξ ∈ Icc (0:ℝ) 1 := cutoff_range C _

theorem low_one (h : ‖ξ‖ ≤ scale j) : low C j ξ = 1 := by
  apply C.one
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos j).le),
    inv_mul_le_iff₀ (scale_pos j),mul_one]
  exact h

theorem low_zero (h : 2 * scale j ≤ ‖ξ‖) : low C j ξ = 0 := by
  apply C.zero
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (scale_pos j).le),
    le_inv_mul_iff₀ (scale_pos j),mul_comm]
  exact h

theorem low_eventually (ξ : X) : ∀ᶠ j in atTop, low C j ξ = 1 :=
  (scale_atTop.eventually (eventually_ge_atTop ‖ξ‖)).mono fun _ h => low_one C h

theorem low_compact (j : ℕ) : HasCompactSupport (low C j) :=
  (isCompact_closedBall (0:X) (2 * scale j)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ hx => mem_closedBall_zero_iff.mpr
      (le_of_not_gt fun h => hx (low_zero C h.le))) isClosed_closedBall)

end Curvature.Sharp
