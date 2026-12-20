import Curvature.Extension.Radial.Shells
import Curvature.Extension.Radial.KernelScale

/-!
# Weighted convolution estimates for one input and one output shell

The near estimate uses only a local integral of the kernel and Young's
inequality. The far estimate is valid even for gain zero. Both estimates
hold for a continuous homogeneous kernel off zero, including the norms
of smooth kernels.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Radial

open Curvature.Extension.Classical (p)

variable {e i j : ℕ} {K f : X → ℂ}

theorem gain_norm_of_le {g : X → ℂ} {B : ℝ} (e : ℕ)
    (h : eLpNorm g 2 (volume.restrict (shell i)) ≤ ENNReal.ofReal B) :
    eLpNorm (fun x => gainWeight e x • g x) 2 (volume.restrict (shell i)) ≤
      ENNReal.ofReal ((3 * shellScale i / shellScale i ^ e) * B) := by
  rw [ENNReal.ofReal_mul (by have := shellScale_pos i; positivity)]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2) (mul_le_mul_right h _)
  filter_upwards [ae_restrict_mem (measurableSet_shell i)] with x hx
  rw [norm_smul, Real.norm_of_nonneg (gainWeight_pos e x).le]
  exact mul_le_mul_of_nonneg_right (gainWeight_bound hx e) (norm_nonneg _)

theorem gain_near_of_le {g : X → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hn : Nat.dist i j ≤ 3) (hf : MemLp (fun x => p x • f x) 2)
    (h : eLpNorm g 2 (volume.restrict (shell i)) ≤
      ENNReal.ofReal (C * shellScale i ^ e) * eLpNorm (piece f j) 2 volume) :
    eLpNorm (fun x => gainWeight e x • g x) 2 (volume.restrict (shell i)) ≤
      ENNReal.ofReal (96 * C * shellWeight i j * pieceSize f j) := by
  refine le_trans (gain_norm_of_le e ?_) (ENNReal.ofReal_le_ofReal
    (shell_near_bound hC (pieceSize_nonneg f j) hn))
  rw [ENNReal.ofReal_mul (by have := shellScale_pos i; positivity)]
  exact h.trans (mul_le_mul_right (piece_L2 hf j).2 _)

theorem convolve_near (hK : Homogeneous ((e : ℤ)-3) K) (h0 : K 0 = 0)
    (hi : ∀ A, IntegrableOn K (ball 0 A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → ℂ}, MemLp (fun x => p x • f x) 2 →
      ∀ {i j : ℕ}, Nat.dist i j ≤ 3 →
      eLpNorm (fun x => gainWeight e x • convolve K (piece f j) x) 2
        (volume.restrict (shell i)) ≤ ENNReal.ofReal (C * shellWeight i j * pieceSize f j) := by
  obtain ⟨C,hC,h⟩ := kernel_local_bound hK h0 hi
  refine ⟨96 * C, by positivity, fun {f} hf {i j} hn => gain_near_of_le hC hn hf ?_⟩
  let J := (ball (0 : X) (20 * shellScale i)).indicator K
  have hJ : Integrable J := (integrable_indicator_iff measurableSet_ball).mpr (hi _)
  have he : convolve K (piece f j) =ᵐ[volume.restrict (shell i)] convolve J (piece f j) := by
    filter_upwards [ae_restrict_mem (measurableSet_shell i)] with x hx
    rw [convolve_swap, convolve_swap]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : piece f j y = 0
    · simp [hy]
    · have hxy := mem_ball_zero_iff.mpr (shell_near hn hx (piece_mem hy))
      exact congrArg (· * piece f j y) (indicator_of_mem hxy K).symm
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((young_two hJ (piece_L2 hf j).1).2.2.trans (mul_le_mul_left (h (shellScale_pos i)) _))

theorem convolve_far (he : e ≤ 2) (hK : Homogeneous ((e : ℤ)-3) K) (h0 : K 0 = 0)
    (hc : ContinuousOn K ({0}ᶜ : Set X)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → ℂ}, MemLp (fun x => p x • f x) 2 →
      ∀ {i j : ℕ}, 3 < Nat.dist i j →
      eLpNorm (fun x => gainWeight e x • convolve K (piece f j) x) 2
        (volume.restrict (shell i)) ≤ ENNReal.ofReal (C * shellWeight i j * pieceSize f j) := by
  obtain ⟨A,hA,hvol⟩ := shell_vol
  obtain ⟨B,hB,hpiece⟩ := piece_L1
  obtain ⟨C,hC,h⟩ := kernel_annulus_bound hK h0 hc
  refine ⟨3 * A * B * C, by positivity, fun {f} hf {i j} hn => ?_⟩
  obtain ⟨U,hu,hU⟩ := shell_far hn
  obtain ⟨hi,hb⟩ := hpiece hf j
  have hsize := pieceSize_nonneg f j
  have hi' : (∫ y, ‖piece f j y‖) ≤ B * Real.sqrt (shellScale j) * pieceSize f j := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  let M := max (shellScale i) (shellScale j)
  have hM : 0 < M := (shellScale_pos i).trans_le (le_max_left _ _)
  let L := C * (M ^ e / M ^ 3)
  have hL : 0 ≤ L := by unfold L; positivity
  have hs (x : X) (hx : x ∈ shell i) :
      ‖convolve K (piece f j) x‖ ≤ L * (B * Real.sqrt (shellScale j) * pieceSize f j) := by
    rw [convolve_swap]
    refine le_trans (norm_integral_le_of_norm_le (hi.norm.const_mul L) ?_) ?_
    · filter_upwards with y
      by_cases hy : piece f j y = 0
      · simp [hy]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h hM (hU x (hu hx) y (piece_mem hy))) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hi' hL
  refine le_trans (gain_norm_of_le e ?_)
    (ENNReal.ofReal_le_ofReal (shell_far_bound he hA hB hC hsize))
  change _ ≤ ENNReal.ofReal ((L * (B * Real.sqrt (shellScale j) * pieceSize f j)) * _)
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2) (mul_le_mul_right (hvol i) _)
  filter_upwards [ae_restrict_mem (measurableSet_shell i)] with x hx
  rw [norm_one, mul_one]
  exact hs x hx

theorem convolve_shell (he : e ≤ 2) (hK : Homogeneous ((e : ℤ)-3) K) (h0 : K 0 = 0)
    (hc : ContinuousOn K ({0}ᶜ : Set X)) (hi : ∀ A, IntegrableOn K (ball 0 A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → ℂ}, MemLp (fun x => p x • f x) 2 →
      ∀ i j, eLpNorm (fun x => gainWeight e x • convolve K (piece f j) x) 2
        (volume.restrict (shell i)) ≤ ENNReal.ofReal (C * shellWeight i j * pieceSize f j) := by
  obtain ⟨A,hA,ha⟩ := convolve_near hK h0 hi
  obtain ⟨B,hB,hb⟩ := convolve_far he hK h0 hc
  refine ⟨max A B, by positivity, fun {f} hf i j => ?_⟩
  have hs := pieceSize_nonneg f j
  have hw := shellWeight_nonneg i j
  rcases le_or_gt (Nat.dist i j) 3 with h|h
  · exact (ha hf h).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  · exact (hb hf h).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))

end Curvature.Extension.Radial
