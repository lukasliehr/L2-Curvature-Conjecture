import Curvature.Analysis.CurveIntegral
import Curvature.Parabolic.Path.First
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An exponential weight for the Volterra operator

Lemma 29.12 (`st:fd031-1:volterra`). The exponential depends on the
absolute difference from the base time. This treats the two orientations
of the integral with the same operator on the whole closed interval.
-/

open Filter MeasureTheory Set Real
open Curvature.Parabolic

noncomputable section

namespace Curvature.Optical

variable {a b : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Integrating the growing exponential in either time direction. -/
theorem integral_exp_distance {β : ℝ} (hβ : 0 < β) (q t : ℝ) :
    (∫ s in min q t..max q t, exp (β * |s - q|)) = (exp (β * |t - q|) - 1) / β := by
  have he (r : ℝ) : (∫ s in (0 : ℝ)..r, exp (β * s)) = (exp (β * r) - 1) / β := by
    rw [intervalIntegral.integral_comp_mul_left exp hβ.ne', integral_exp, mul_zero, exp_zero]
    simp [div_eq_inv_mul]
  rcases le_total q t with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ = ∫ s in q..t, exp (β * (s - q)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h]
        intro s hs
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_right (fun x => exp (β * x)), sub_self, he]
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm t q, abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ = ∫ s in t..q, exp (β * (q - s)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h]
        intro s hs
        dsimp only
        rw [abs_sub_comm s q, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun x => exp (β * x)), sub_self, he]

abbrev Path (a b : ℝ) (Y : Type*) [TopologicalSpace Y] := C(Icc a b, Y)

/-- Multiplication by the pointwise exponential, in the ordinary supremum norm. -/
def pathWeight (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : Icc a b) (β : ℝ) : Path a b Y →L[ℝ] Path a b Y :=
  pathOperator (E := Y) (F := Y)
    ⟨fun t => exp (β * |(t : ℝ) - q|) • (1 : Y →L[ℝ] Y), by fun_prop⟩

theorem pathWeight_apply (q : Icc a b) (β : ℝ) (f : Path a b Y) (t : Icc a b) :
    pathWeight Y q β f t = exp (β * |(t : ℝ) - q|) • f t := rfl

theorem pathWeight_inv (q : Icc a b) (β : ℝ) :
    pathWeight Y q (-β) * pathWeight Y q β = 1 := by
  ext f t
  change pathWeight Y q (-β) (pathWeight Y q β f) t = f t
  rw [pathWeight_apply, pathWeight_apply, smul_smul, ← Real.exp_add, neg_mul,
    neg_add_cancel, exp_zero, one_smul]

variable [CompleteSpace Y]

def volterraOperator (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) :
    Path a b Y →L[ℝ] Path a b Y :=
  (CurveIntegral.primitive (q.property.1.trans q.property.2) q).comp (coefficientMap A)

theorem volterraOperator_apply (q : Icc a b) (A : Path a b (Y →L[ℝ] Y)) (h : Path a b Y)
    (t : Icc a b) :
    volterraOperator q A h t =
      CurveIntegral.integral (q.property.1.trans q.property.2) (pathOperator A h) q t := rfl

omit [CompleteSpace Y] in
private theorem oriented_norm_le (q t : ℝ) (f : ℝ → Y) :
    ‖∫ s in q..t, f s‖ ≤ ∫ s in min q t..max q t, ‖f s‖ := by
  rcases le_total q t with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact intervalIntegral.norm_integral_le_integral_norm h
  · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, norm_neg]
    exact intervalIntegral.norm_integral_le_integral_norm h

theorem volterra_growing_bound (q : Icc a b) (A : Path a b (Y →L[ℝ] Y))
    {β : ℝ} (hβ : 0 < β) (h : Path a b Y) (t : Icc a b) :
    ‖volterraOperator q A (pathWeight Y q β h) t‖ ≤
      ‖A‖ * ‖h‖ * ((exp (β * |(t : ℝ) - q|) - 1) / β) := by
  let f := pathOperator A (pathWeight Y q β h)
  let g := CurveIntegral.extend (q.property.1.trans q.property.2) f
  have hc : Continuous g := CurveIntegral.continuous_extend _ _
  have he : Continuous (fun s : ℝ => ‖A‖ * ‖h‖ * exp (β * |s - q|)) := by fun_prop
  rw [← integral_exp_distance hβ, ← intervalIntegral.integral_const_mul]
  refine (oriented_norm_le q t g).trans (intervalIntegral.integral_mono_on
    min_le_max (hc.norm.intervalIntegrable _ _) (he.intervalIntegrable _ _) ?_)
  intro s hs
  have hsa := (le_min q.property.1 t.property.1).trans hs.1
  have hsb := hs.2.trans (max_le q.property.2 t.property.2)
  let u : Icc a b := ⟨s, hsa, hsb⟩
  rw [show g s = f u from CurveIntegral.extend_coe _ _ u]
  change ‖A u (pathWeight Y q β h u)‖ ≤ _
  rw [pathWeight_apply]
  refine ((A u).le_opNorm _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ ‖A‖ * (exp (β * |s - q|) * ‖h‖) := mul_le_mul (A.norm_coe_le_norm u)
        (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm u) (exp_pos _).le)
        (by positivity) (norm_nonneg A)
    _ = _ := by ring

/-- After conjugation, the operator norm is at most `‖A‖ / β`. -/
theorem volterra_conjugate_bound (q : Icc a b) (A : Path a b (Y →L[ℝ] Y))
    {β : ℝ} (hβ : 0 < β) :
    ‖pathWeight Y q (-β) * volterraOperator q A * pathWeight Y q β‖ ≤ ‖A‖ / β := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖pathWeight Y q (-β) (volterraOperator q A (pathWeight Y q β h)) t‖ ≤ _
  rw [pathWeight_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le, neg_mul]
  let x := β * |(t : ℝ) - q|
  refine (mul_le_mul_of_nonneg_left (volterra_growing_bound q A hβ h t) (exp_pos _).le).trans ?_
  calc
    _ ≤ exp (-x) * (‖A‖ * ‖h‖ * (exp x / β)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hβ.le) (by positivity)) (exp_pos _).le
    _ = ‖A‖ / β * ‖h‖ := by
      rw [exp_neg]
      field_simp

end Curvature.Optical
