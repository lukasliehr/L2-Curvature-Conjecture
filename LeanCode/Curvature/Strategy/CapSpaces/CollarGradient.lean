import Curvature.Coulomb.Window.Paths
import Curvature.Sequence.Holder

/-!
# Uniform integrability of the gradient from a finite cover

Lemma `st:fd039-1:collar-gradient`. A path into `C_b^1` on a compact interval is bounded, so
finitely many intervals bound the first derivatives at all times. The bound in `L³(dx)`
interpolates between `L²(dx)` and the essential supremum.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Connection.Buffer (Cb)
open Coulomb.Window (BoundedPath)
open Sobolev (Domain axis classicalGradient)
open Weighted (JetIndex)

local notation "X" => Domain 3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Euclidean length of the gradient is at most `√3` times the norm of `C_b^1`. -/
theorem gradient_le_bounded (u : Cb 1 V) (x : X) :
    ‖classicalGradient (Cb.field u) x‖ ≤ √3 * ‖u‖ := by
  have h (i : Fin 3) : ‖fderiv ℝ (Cb.field u) x (axis i)‖ ≤ ‖u‖ := by
    let α : JetIndex 1 := ⟨Mixed.unitIndex i,Weighted.mem_indices.mpr (Weighted.degree_unit i).le⟩
    have he : fderiv ℝ (Cb.field u) x (axis i) = Cb.read α u x := by
      rw [Cb.represents]
      have hs := Connection.Buffer.step (r := 1) (α := 0) (Cb.regular u) (by simp) i x
      rw [zero_add,Mixed.derivs_zero] at hs
      exact hs.symm
    rw [he,Cb.norm_eq]
    exact ((Cb.read α u).norm_coe_le_norm x).trans
      (Finset.single_le_sum (f := fun α => ‖Cb.read α u‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ α))
  rw [PiLp.norm_eq_of_L2,← Real.sqrt_sq (norm_nonneg u),← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq ?_)
  simp

/-- Interpolation between `L²` and the essential supremum. -/
theorem three_le {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {μ : Measure Y}
    {f : Y → E} (hf : Measurable fun x => ‖f x‖) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ (2/3:ℝ) * eLpNorm f ⊤ μ ^ (1/3:ℝ) := by
  have h := Sequence.interpolation (μ := μ) (p₀ := 2) (p₁ := ⊤) (p := 3) hf
    (θ := 1/3) (by constructor <;> norm_num) (by
      rw [ENNReal.div_top,add_zero,← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_div_of_pos (by norm_num),← ENNReal.ofReal_ofNat 3,
        ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num)
  rwa [show (1:ℝ) - 1/3 = 2/3 by norm_num] at h

/-- **Lemma** `st:fd039-1:collar-gradient`, for arrays with values in a Euclidean space. Symmetric
matrices with the Frobenius norm are the case of the text. The intervals `[a_j,b_j]` cover `[0,S]`,
and the array is continuous on each of them in the norm of `C_b^1`. -/
theorem collar_gradient [FiniteDimensional ℝ V] {S B₂ : ℝ} {f : ℝ → X → V} {N : ℕ}
    {a b : Fin N → ℝ} (hab : ∀ j, a j < b j) (hc : ⋃ j, Icc (a j) (b j) = Icc 0 S)
    (hf : ∀ j, BoundedPath (a j) (b j) 0 1 f)
    (h₂ : ∀ t ∈ Icc 0 S, eLpNorm (classicalGradient (f t)) 2 volume ≤ ENNReal.ofReal B₂) :
    let B := ⨆ t ∈ Icc 0 S, eLpNorm (classicalGradient (f t)) ⊤ volume
    B < ⊤ ∧ ⨆ t ∈ Icc 0 S, eLpNorm (classicalGradient (f t)) 3 volume ≤
      ENNReal.ofReal B₂ ^ (2/3:ℝ) * B ^ (1/3:ℝ) := by
  intro B
  have hb (j : Fin N) : ∃ C : ℝ, ∀ t ∈ Icc (a j) (b j),
      eLpNorm (classicalGradient (f t)) ⊤ volume ≤ ENNReal.ofReal C := by
    obtain ⟨F,hF,he⟩ := hf j
    rw [Connection.Buffer.Path,if_neg (hab j).ne] at hF
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨√3 * C,fun t ht => ?_⟩
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
    rw [← he t ht]
    exact (gradient_le_bounded (F t) x).trans
      (mul_le_mul_of_nonneg_left (hC t ht) (Real.sqrt_nonneg _))
  choose C hC using hb
  have hB : B < ⊤ := by
    refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_)
      (ENNReal.ofReal_lt_top (r := ∑ j, |C j|))
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ▸ ht : t ∈ ⋃ j, Icc (a j) (b j))
    refine (hC j t hj).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_))
    exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  refine ⟨hB,iSup₂_le fun t ht => ?_⟩
  have hm : Measurable fun x => ‖classicalGradient (f t) x‖ := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hc ▸ ht : t ∈ ⋃ j, Icc (a j) (b j))
    obtain ⟨F,-,he⟩ := hf j
    rw [← he t hj]
    exact (Sobolev.classicalGradient_continuous (Cb.regular (F t))).norm.measurable
  refine (three_le hm).trans (mul_le_mul' (ENNReal.rpow_le_rpow (h₂ t ht) (by norm_num))
    (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => eLpNorm (classicalGradient (f t)) ⊤ volume) t ht

end Curvature.Strategy.CapSpaces
