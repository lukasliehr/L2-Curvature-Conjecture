import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Weighted.WeakCalculus.Integration
import Mathlib.Analysis.Matrix.Normed

/-!
# Matrix integration by parts on an open set

Lemma `st:xb-038:matrix-ibp`. The support assumption concerns the
restriction to the open set. The local integration theorem allows
arbitrary values outside it, so no regularity across its boundary
is imposed on either field.
-/

open Filter MeasureTheory Set
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Sobolev (Domain axis compactIn_of_relative local_inner_ibp)

variable {m d e : ℕ} {U : Set (Domain m)}

theorem parts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y : Domain m → E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hY : ContDiffOn ℝ 1 Y U) (hk : HasCompactSupport (U.restrict Y)) (a : Fin m) :
    IntegrableOn (fun x => ⟪X x,Y x⟫) U volume ∧
    IntegrableOn (fun x => ⟪fderiv ℝ X x (axis a),Y x⟫) U volume ∧
    IntegrableOn (fun x => ⟪X x,fderiv ℝ Y x (axis a)⟫) U volume ∧
    (∫ x in U, ⟪fderiv ℝ X x (axis a),Y x⟫) =
      -(∫ x in U, ⟪X x,fderiv ℝ Y x (axis a)⟫) := by
  have hc := compactIn_of_relative hk
  obtain ⟨hy,hx,he⟩ := local_inner_ibp (μ := volume) (axis a) hU hX hY (.inr hc)
  refine ⟨?_,hx,hy,neg_eq_iff_eq_neg.mp he.symm⟩
  obtain ⟨K,hK,hs,hz⟩ := hc
  have hxy : ContinuousOn (fun x => ⟪X x,Y x⟫) U := hX.continuousOn.inner hY.continuousOn
  have hi := (hxy.mono hs).integrableOn_compact (μ := volume) hK
  rw [← integrable_indicator_iff hU.measurableSet]
  refine ((integrable_indicator_iff hK.measurableSet).mpr hi).congr (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,indicator_of_mem (hs hx)]
  rw [indicator_of_notMem hx]
  by_cases hu : x ∈ U
  · rw [indicator_of_mem hu,hz x hu hx,inner_zero_right]
  rw [indicator_of_notMem hu]

local notation "M" => Matrix (Fin d) (Fin e) ℝ

private theorem frobenius_sq (A : M) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]

local instance : InnerProductSpace ℝ M where
  inner A B := ∑ i, ∑ j, A i j * B i j
  norm_sq_eq_re_inner A := by simpa [sq] using frobenius_sq A
  conj_inner_symm A B := by simp [mul_comm]
  add_left A B C := by simp [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  smul_left A B c := by simp [Matrix.smul_apply,Finset.mul_sum,mul_assoc]

def frobenius (A B : M) : ℝ := ∑ i, ∑ j, A i j * B i j

theorem matrix_parts {X Y : Domain m → M} (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (hY : ContDiffOn ℝ ∞ Y U) (hk : HasCompactSupport (U.restrict Y)) (a : Fin m) :
    IntegrableOn (fun x => frobenius (X x) (Y x)) U volume ∧
    IntegrableOn (fun x => frobenius (fderiv ℝ X x (axis a)) (Y x)) U volume ∧
    IntegrableOn (fun x => frobenius (X x) (fderiv ℝ Y x (axis a))) U volume ∧
    (∫ x in U, frobenius (fderiv ℝ X x (axis a)) (Y x)) =
      -(∫ x in U, frobenius (X x) (fderiv ℝ Y x (axis a))) :=
  parts hU (hX.of_le (by simp)) (hY.of_le (by simp)) hk a

end Curvature.Elliptic.ScalarChart
