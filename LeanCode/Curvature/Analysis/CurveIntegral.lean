import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Integrals of continuous curves on a closed interval

Lemma 29.3, `st:xb-031:curve-integrals` (part06.tex, lines 2939–3038).
The domain of the continuous maps is the interval subtype. Derivatives
on this interval use the clamped representative and `HasDerivWithinAt`,
which also makes sense on singleton intervals.
-/

open MeasureTheory Set

noncomputable section

namespace Curvature.CurveIntegral

variable {a b : ℝ} (hab : a ≤ b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a curve by its two endpoint values. -/
def extend (f : C(Icc a b, E)) (v : ℝ) : E :=
  f ⟨min b (max a v), le_min hab (le_max_left _ _), min_le_left _ _⟩

omit [NormedSpace ℝ E] in
theorem continuous_extend (f : C(Icc a b, E)) : Continuous (extend hab f) :=
  f.continuous.comp (Continuous.subtype_mk (by fun_prop) _)

omit [NormedSpace ℝ E] in
@[simp] theorem extend_coe (f : C(Icc a b, E)) (t : Icc a b) :
    extend hab f t = f t := by
  apply congrArg f
  exact Subtype.ext (by simp [max_eq_right t.property.1, min_eq_right t.property.2])

omit [NormedSpace ℝ E] in
theorem intervalIntegrable (f : C(Icc a b, E)) (q t : Icc a b) :
    IntervalIntegrable (extend hab f) volume q t :=
  (continuous_extend hab f).intervalIntegrable _ _

/-- Oriented Bochner integral of a curve, in either endpoint order. -/
def integral (f : C(Icc a b, E)) (q t : Icc a b) : E :=
  ∫ v in (q : ℝ)..(t : ℝ), extend hab f v

@[simp] theorem integral_same (f : C(Icc a b, E)) (q : Icc a b) :
    integral hab f q q = 0 := intervalIntegral.integral_same

theorem integral_symm (f : C(Icc a b, E)) (q t : Icc a b) :
    integral hab f t q = -integral hab f q t := intervalIntegral.integral_symm _ _

theorem integral_adjacent (f : C(Icc a b, E)) (q s t : Icc a b) :
    integral hab f q s + integral hab f s t = integral hab f q t :=
  intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable hab f q s) (intervalIntegrable hab f s t)

theorem integral_add (f g : C(Icc a b, E)) (q t : Icc a b) :
    integral hab (f + g) q t = integral hab f q t + integral hab g q t :=
  intervalIntegral.integral_add (intervalIntegrable hab f q t) (intervalIntegrable hab g q t)

theorem integral_smul (c : ℝ) (f : C(Icc a b, E)) (q t : Icc a b) :
    integral hab (c • f) q t = c • integral hab f q t :=
  intervalIntegral.integral_smul c (extend hab f)

theorem norm_integral_le (f : C(Icc a b, E)) (q t : Icc a b) :
    ‖integral hab f q t‖ ≤ |(t : ℝ) - q| * ‖f‖ := by
  rw [mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (f := extend hab f) fun v _ => f.norm_coe_le_norm _

/-- Integration at fixed endpoints as a bounded linear operator. -/
def integralCLM (q t : Icc a b) : C(Icc a b, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => integral hab f q t
      map_add' := fun f g => integral_add hab f g q t
      map_smul' := fun c f => integral_smul hab c f q t }
    |(t : ℝ) - q| (fun f => norm_integral_le hab f q t)

@[simp] theorem integralCLM_apply (q t : Icc a b) (f : C(Icc a b, E)) :
    integralCLM hab q t f = integral hab f q t := rfl

theorem norm_integralCLM_le (q t : Icc a b) :
    ‖integralCLM (E := E) hab q t‖ ≤ |(t : ℝ) - q| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun f => norm_integral_le hab f q t

theorem norm_evalCLM_le (t : Icc a b) : ‖ContinuousMap.evalCLM ℝ (M := E) t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  exact f.norm_coe_le_norm t

theorem norm_integral_le_integral_norm (f : C(Icc a b, E)) {q t : Icc a b} (h : q ≤ t) :
    ‖integral hab f q t‖ ≤ ∫ v in (q : ℝ)..(t : ℝ), ‖extend hab f v‖ :=
  intervalIntegral.norm_integral_le_integral_norm (show (q : ℝ) ≤ t from h)

theorem integral_mono {g₁ g₂ : C(Icc a b, ℝ)} {q t : Icc a b} (h : q ≤ t)
    (hle : ∀ s ∈ Icc q t, g₁ s ≤ g₂ s) :
    integral hab g₁ q t ≤ integral hab g₂ q t := by
  refine intervalIntegral.integral_mono_on h (intervalIntegrable hab g₁ q t)
    (intervalIntegrable hab g₂ q t) ?_
  intro v hv
  let s : Icc a b := ⟨v, q.property.1.trans hv.1, hv.2.trans t.property.2⟩
  change extend hab g₁ s ≤ extend hab g₂ s
  rw [extend_coe, extend_coe]
  exact hle s ⟨hv.1, hv.2⟩

variable [CompleteSpace E]

private theorem continuous_integral (q : Icc a b) (f : C(Icc a b, E)) :
    Continuous (integral hab f q) := by
  have hc : Continuous (fun t : ℝ => ∫ v in (q : ℝ)..t, extend hab f v) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((continuous_extend hab f).integral_hasStrictDerivAt q t).hasDerivAt.continuousAt
  exact hc.comp continuous_subtype_val

private theorem radius_nonneg (q : Icc a b) : 0 ≤ max (b - q) (q - a) :=
  (sub_nonneg.mpr q.property.2).trans (le_max_left _ _)

private theorem norm_primitive_bound (q : Icc a b) (f : C(Icc a b, E)) :
    ‖(⟨integral hab f q, continuous_integral hab q f⟩ : C(Icc a b, E))‖ ≤
      max (b - q) (q - a) * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (radius_nonneg q) (norm_nonneg _))).mpr fun t =>
    (norm_integral_le hab f q t).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_sub_right t.property.2 _).trans (le_max_left _ _),
      (sub_le_sub_left t.property.1 _).trans (le_max_right _ _)⟩

/-- Integration from a fixed base point as an operator on continuous curves. -/
def primitive (q : Icc a b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨integral hab f q, continuous_integral hab q f⟩
      map_add' := fun f g => ContinuousMap.ext fun t => integral_add hab f g q t
      map_smul' := fun c f => ContinuousMap.ext fun t => integral_smul hab c f q t }
    (max (b - q) (q - a)) (norm_primitive_bound hab q)

@[simp] theorem primitive_apply (q : Icc a b) (f : C(Icc a b, E)) (t : Icc a b) :
    primitive hab q f t = integral hab f q t := rfl

theorem norm_primitive_le (q : Icc a b) :
    ‖primitive (E := E) hab q‖ ≤ max (b - q) (q - a) :=
  ContinuousLinearMap.opNorm_le_bound _ (radius_nonneg q) (norm_primitive_bound hab q)

theorem primitive_hasDerivWithinAt (q : Icc a b) (f : C(Icc a b, E)) (t : Icc a b) :
    HasDerivWithinAt (extend hab (primitive hab q f)) (f t) (Icc a b) t := by
  have h := (continuous_extend hab f).integral_hasStrictDerivAt q t
  rw [extend_coe] at h
  refine h.hasDerivAt.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · exact extend_coe hab (primitive hab q f) ⟨x, hx⟩
  · exact extend_coe hab (primitive hab q f) t

/-- Integrating a continuous within-interval derivative recovers the increment,
including reversed endpoints and the degenerate interval. -/
theorem sub_eq_integral {w f : C(Icc a b, E)}
    (hw : ∀ v : Icc a b, HasDerivWithinAt (extend hab w) (f v) (Icc a b) v)
    (q t : Icc a b) : w t - w q = integral hab f q t := by
  have step (x y : Icc a b) (hxy : x ≤ y) : integral hab f x y = w y - w x := by
    have hd (v : ℝ) (hv : v ∈ Ioo (x : ℝ) (y : ℝ)) :
        HasDerivAt (extend hab w) (extend hab f v) v := by
      have ha := x.property.1.trans_lt hv.1
      have hb := hv.2.trans_le y.property.2
      let s : Icc a b := ⟨v, ha.le, hb.le⟩
      change HasDerivAt (extend hab w) (extend hab f s) s
      rw [extend_coe]
      exact (hw s).hasDerivAt (Icc_mem_nhds ha hb)
    simpa only [integral, extend_coe] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (x : ℝ) ≤ y from hxy)
        (continuous_extend hab w).continuousOn hd (intervalIntegrable hab f x y)
  rcases le_total q t with h | h
  · exact (step q t h).symm
  · rw [integral_symm, step t q h, neg_sub]

end Curvature.CurveIntegral
