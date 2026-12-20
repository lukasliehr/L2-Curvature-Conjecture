import Curvature.Extension.Radial.Shells
import Curvature.Measure.LengthTriangle
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Absolute convergence of the weighted shell series

`sc:ce-radial:first-order`. The summability of the input is in the
square norm only. Summing absolute values is done separately on each
output shell before gluing those estimates in the square norm again.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Radial

open Curvature.Extension.Classical (p)

theorem shell_series {E : Type*} [NormedAddCommGroup E] {f : X → ℂ}
    (hf : MemLp (fun x => p x • f x) 2) {C : ℝ} (hC : 0 ≤ C) {g : ℕ → X → E}
    (hm : ∀ j, AEStronglyMeasurable (g j) volume)
    (h : ∀ i j, eLpNorm (g j) 2 (volume.restrict (shell i)) ≤
      ENNReal.ofReal (C * shellWeight i j * pieceSize f j)) :
    (∀ᵐ x, Summable (fun j => ‖g j x‖)) ∧ MemLp (fun x => ∑' j, ‖g j x‖) 2 ∧
    eLpNorm (fun x => ∑' j, ‖g j x‖) 2 volume ≤
      ENNReal.ofReal (C * rowBound) * eLpNorm (fun x => p x • f x) 2 volume := by
  let a := pieceSize f
  let b := fun i => C * ∑' j, shellWeight i j * a j
  have ha : ∀ i, 0 ≤ a i := pieceSize_nonneg f
  have hsum := pieceSize_sum hf
  have hr := shell_row_summable ha hsum.summable
  have hb (i : ℕ) : 0 ≤ b i :=
    mul_nonneg hC (tsum_nonneg fun j => mul_nonneg (shellWeight_nonneg i j) (ha j))
  have hg (i : ℕ) : ∑' j, eLpNorm (g j) 2 (volume.restrict (shell i)) ≤ ENNReal.ofReal (b i) := by
    unfold b
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg hC (mul_nonneg (shellWeight_nonneg i j) (ha j))) ((hr i).mul_left C)]
    exact ENNReal.tsum_le_tsum fun j => by simpa only [mul_assoc, a] using h i j
  have hi : ∀ᵐ x, Summable (fun j => ‖g j x‖) := by
    have hu := (ae_restrict_iUnion_iff (μ := volume) shell
      (fun x => Summable fun j => ‖g j x‖)).mpr fun i =>
        summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (fun j => (hm j).restrict) ((hg i).trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [shell_cover, Measure.restrict_univ] using hu
  have hlocal (i : ℕ) : eLpNorm (fun x => ∑' j, ‖g j x‖) 2 (volume.restrict (shell i)) ≤
      ENNReal.ofReal (b i) := by
    refine (eLpNorm_tsum_le_tsum (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (f := fun j x => ‖g j x‖) (fun j => (hm j).norm.restrict)
      (ae_restrict_of_ae hi)).trans ?_
    simpa only [eLpNorm_norm] using hg i
  have he (s : Finset ℕ) : ∑ i ∈ s, b i ^ 2 ≤
      (C * rowBound * (eLpNorm (fun x => p x • f x) 2 volume).toReal) ^ 2 := by
    simp only [b, mul_pow, ← Finset.mul_sum, mul_assoc]
    have h₀ := shell_finite_bound ha hsum.summable s
    rw [show (∑' j, a j ^ 2) = _ from hsum.tsum_eq] at h₀
    exact mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)
  have hsm := summable_of_sum_le (f := fun i => b i ^ 2) (fun _ => sq_nonneg _) he
  obtain ⟨hl, hn⟩ := shell_L2
    (AEStronglyMeasurable.tsum (f := fun j x => ‖g j x‖) fun j => (hm j).norm) hb hsm hlocal
  refine ⟨hi, hl, hn.trans ?_⟩
  have hp := mul_nonneg hC rowBound_pos.le
  have ht := Real.sqrt_le_iff.mpr ⟨mul_nonneg hp ENNReal.toReal_nonneg,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) he⟩
  exact (ENNReal.ofReal_le_ofReal ht).trans_eq (by rw [ENNReal.ofReal_mul hp,
    ENNReal.ofReal_toReal hf.2.ne])

end Curvature.Extension.Radial
