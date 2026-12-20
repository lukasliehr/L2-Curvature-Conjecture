import Curvature.Extension.Radial.ShellGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Input norms and gluing across dyadic shells

The physical space decomposition of `sc:ce-radial:first-order`. The pointwise
lower bound on the weight is valid also on the entire innermost shell.
All real-valued sizes in the estimates are converted from finite norms.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real

noncomputable section

namespace Curvature.Extension.Radial

open Curvature.Extension.Classical (p p_pos p_continuous)

private theorem norm_sq {E : Type*} [NormedAddCommGroup E] (f : X → E) (μ : Measure X) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

private theorem sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simpa only [ENNReal.rpow_two] using h

theorem shell_vol : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    eLpNorm (fun _ : X => (1 : ℝ)) 2 (volume.restrict (shell i)) ≤
      ENNReal.ofReal (C * shellScale i * Real.sqrt (shellScale i)) := by
  refine ⟨√(32 * π / 3), Real.sqrt_nonneg _, fun i => sq_le ?_⟩
  have hi := shellScale_pos i
  rw [norm_sq, ← ENNReal.ofReal_pow (by positivity)]
  simp only [enorm_one, one_pow, lintegral_const, Measure.restrict_apply_univ, one_mul]
  refine (measure_mono (shell_subset i)).trans ?_
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_pow, mul_pow, Real.sq_sqrt hi.le,
    Real.sq_sqrt (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

variable {f : X → ℂ}

theorem measurable_of_weighted (hf : MemLp (fun x => p x • f x) 2) :
    AEStronglyMeasurable f volume := by
  have he : f = (fun x => (p x)⁻¹) • (fun x => p x • f x) :=
    funext fun x => (inv_smul_smul₀ (p_pos x).ne' (f x)).symm
  rw [he]
  exact (p_continuous.inv₀ (fun x => (p_pos x).ne')).aestronglyMeasurable.smul hf.1

theorem piece_L2 (hf : MemLp (fun x => p x • f x) 2) (i : ℕ) :
    MemLp (piece f i) 2 ∧ eLpNorm (piece f i) 2 volume ≤
      ENNReal.ofReal (pieceSize f i / shellScale i) := by
  have hi := shellScale_pos i
  have hw : ∀ᵐ x ∂volume.restrict (shell i), ‖f x‖ ≤ (shellScale i)⁻¹ * ‖p x • f x‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_shell i)] with x hx
    rw [norm_smul, Real.norm_of_nonneg (p_pos x).le, inv_mul_eq_div, le_div_iff₀ hi, mul_comm]
    exact mul_le_mul_of_nonneg_right (shell_p hx).1 (norm_nonneg _)
  have he : eLpNorm (piece f i) 2 volume ≤ ENNReal.ofReal (pieceSize f i / shellScale i) := by
    rw [piece, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_shell i),
      div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), pieceSize,
      ENNReal.ofReal_toReal (hf.restrict _).2.ne]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw 2
  exact ⟨⟨(measurable_of_weighted hf).indicator (measurableSet_shell i),
    he.trans_lt ENNReal.ofReal_lt_top⟩, he⟩

theorem piece_L1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → ℂ}, MemLp (fun x => p x • f x) 2 →
    ∀ i, Integrable (piece f i) ∧ eLpNorm (piece f i) 1 volume ≤
      ENNReal.ofReal (C * Real.sqrt (shellScale i) * pieceSize f i) := by
  obtain ⟨C, hc, hvol⟩ := shell_vol
  refine ⟨C, hc, fun {f} hf i => ?_⟩
  obtain ⟨hmem, hle⟩ := piece_L2 hf i
  have hi := shellScale_pos i
  have hs := pieceSize_nonneg f i
  have hb : eLpNorm (piece f i) 1 volume ≤
      ENNReal.ofReal (C * Real.sqrt (shellScale i) * pieceSize f i) := by
    have hu := hvol i
    rw [eLpNorm_const' _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp), enorm_one, one_mul] at hu
    have ht := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (μ := volume.restrict (shell i)) (measurable_of_weighted hf).restrict
    rw [show 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal =
        1 / (2 : ℝ≥0∞).toReal by norm_num] at ht
    rw [piece, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_shell i)] at hle ⊢
    refine ht.trans ((mul_le_mul' hle hu).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  exact ⟨memLp_one_iff_integrable.mp ⟨hmem.1, hb.trans_lt ENNReal.ofReal_lt_top⟩, hb⟩

theorem shell_squares {E : Type*} [NormedAddCommGroup E] (f : X → E) :
    eLpNorm f 2 volume ^ 2 = ∑' i, eLpNorm f 2 (volume.restrict (shell i)) ^ 2 := by
  simp only [norm_sq]
  simpa only [shell_cover, Measure.restrict_univ] using
    lintegral_iUnion (μ := volume) measurableSet_shell shell_disjoint (fun x => ‖f x‖ₑ ^ 2)

theorem pieceSize_sum (hf : MemLp (fun x => p x • f x) 2) :
    HasSum (fun i => pieceSize f i ^ 2) ((eLpNorm (fun x => p x • f x) 2 volume).toReal ^ 2) := by
  let a := fun i => eLpNorm (fun x => p x • f x) 2 (volume.restrict (shell i)) ^ 2
  have he : ∑' i, a i = eLpNorm (fun x => p x • f x) 2 volume ^ 2 := (shell_squares _).symm
  have ht : ∑' i, a i ≠ ⊤ := he ▸ ENNReal.pow_ne_top hf.2.ne
  have h := (ENNReal.summable_toReal ht).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.pow_ne_top (hf.restrict (shell i)).2.ne)] at h
  rw [he, ENNReal.toReal_pow] at h
  simpa only [pieceSize, a, ENNReal.toReal_pow] using h

theorem shell_L2 {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hfm : AEStronglyMeasurable f volume) {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hs : Summable (fun i => b i ^ 2))
    (h : ∀ i, eLpNorm f 2 (volume.restrict (shell i)) ≤ ENNReal.ofReal (b i)) :
    MemLp f 2 ∧ eLpNorm f 2 volume ≤ ENNReal.ofReal (Real.sqrt (∑' i, b i ^ 2)) := by
  have ht : eLpNorm f 2 volume ≤ ENNReal.ofReal (Real.sqrt (∑' i, b i ^ 2)) := by
    apply sq_le
    rw [shell_squares, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [ENNReal.ofReal_pow (hb i)]
    exact pow_le_pow_left' (h i) _
  exact ⟨⟨hfm, ht.trans_lt ENNReal.ofReal_lt_top⟩, ht⟩

end Curvature.Extension.Radial
