import Curvature.Regional.Restriction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Multiplication by the columns of a Borel linear map

Lemma `st:fd181-1:regional-atoms`. Use a real multiplier after
taking the real part of each scalar class. Thus the same real
matrix acts on all four components before the norm estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Regional

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def column {b : X → V} (hb : MemLp b ⊤ μ) : Lp ℝ 2 μ →L[ℝ] Lp V 2 μ :=
  (ContinuousLinearMap.lsmul ℝ (E := V) ℝ).flip.holderL μ ⊤ 2 2 (hb.toLp _)

theorem column_ae {b : X → V} (hb : MemLp b ⊤ μ) (u : Lp ℝ 2 μ) :
    ⇑(column hb u) =ᵐ[μ] fun p => u p • b p := by
  refine ((ContinuousLinearMap.lsmul ℝ (E := V) ℝ).flip.coeFn_holder
    (r := 2) (hb.toLp _) u).trans ?_
  filter_upwards [hb.coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem columns_ae {ι : Type*} [Fintype ι] {B : ι → X → V}
    (hb : ∀ i, MemLp (B i) ⊤ μ) (u : ι → Lp ℝ 2 μ) {f : ι → X → ℝ}
    (he : ∀ i, ⇑(u i) =ᵐ[μ] f i) :
    ⇑(∑ i, column (hb i) (u i)) =ᵐ[μ] fun p => ∑ i, f i p • B i p := by
  have hh (i : ι) : ⇑(column (hb i) (u i)) =ᵐ[μ] fun p => f i p • B i p := by
    refine (column_ae _ _).trans ?_
    filter_upwards [he i] with p hp
    rw [hp]
  refine (Lp.coeFn_finsetSum Finset.univ (fun i => column (hb i) (u i))).trans ?_
  filter_upwards [ae_all_iff.mpr hh] with p hp
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hp i

omit [NormedSpace ℝ V] in
theorem two_square {f : X → V} :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
  simp only [ENNReal.rpow_two]

theorem le_of_square {a b : ℝ≥0∞} (h : a^2 ≤ b^2) : a ≤ b := by
  have H := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_two,← ENNReal.rpow_two,ENNReal.rpow_rpow_inv two_ne_zero,
    ENNReal.rpow_rpow_inv two_ne_zero] at H

end Curvature.Regional
