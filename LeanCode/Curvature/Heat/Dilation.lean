import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bochner integrals on the positive half-line

Part 5, `st:xb-024:time-dilation`. Both the restricted-line statement
and its subtype version use positive real dilation and real scalar
multiplication on the target, including a complex Banach space.
-/

open MeasureTheory Set

noncomputable section

namespace Curvature.Heat

abbrev Time := Ioi (0 : ℝ)

def timeMeasure : Measure Time := volume.comap Subtype.val

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {u : Time → E}

omit [NormedSpace ℝ E] in
theorem integrable_time (hu : Continuous u) (hn : Integrable (fun t => ‖u t‖) timeMeasure) :
    Integrable u timeMeasure :=
  (integrable_norm_iff hu.aestronglyMeasurable).mp hn

theorem time_dilation_on [CompleteSpace E] {v : ℝ → E} (hv : IntegrableOn v Time) (hc : 0 < c) :
    IntegrableOn (fun s => c • v (c*s)) Time ∧
    (∫ s in Time, c • v (c*s)) = ∫ s in Time, v s := by
  have hi : IntegrableOn (fun s => v (c*s)) Time :=
    (integrableOn_Ioi_comp_mul_left_iff v 0 hc).mpr (by rwa [mul_zero])
  refine ⟨hi.smul c, ?_⟩
  rw [integral_smul, integral_comp_mul_left_Ioi v 0 hc, mul_zero,
    smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

def scaleTime (hc : 0 < c) (s : Time) : Time := ⟨c * s.val, mul_pos hc s.property⟩

theorem time_dilation [CompleteSpace E] (hu : Integrable u timeMeasure) (hc : 0 < c) :
    Integrable (fun s => c • u (scaleTime hc s)) timeMeasure ∧
    (∫ s, c • u (scaleTime hc s) ∂timeMeasure) = ∫ s, u s ∂timeMeasure := by
  let v : ℝ → E := fun s => if hs : 0 < s then u ⟨s,hs⟩ else 0
  have he (s : Time) : v s = u s := dif_pos s.property
  have he' : (v ∘ Subtype.val : Time → E) = u := funext he
  have hv : IntegrableOn v Time := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
    (by rw [he']; exact hu)
  obtain ⟨hi,h⟩ := time_dilation_on hv hc
  let w := fun s => c • v (c*s)
  have hw (s : Time) : w s = c • u (scaleTime hc s) := congrArg (c • ·) (he (scaleTime hc s))
  have hi' := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hi
  refine ⟨?_,?_⟩
  · rw [← show (w ∘ Subtype.val : Time → E) = _ from funext hw]
    exact hi'
  · change (∫ s : Time, c • u (scaleTime hc s) ∂volume.comap Subtype.val) = _
    simp_rw [← hw]
    rw [integral_subtype_comap measurableSet_Ioi w, show (∫ s in Time, w s) = _ from h,
      ← integral_subtype_comap measurableSet_Ioi v]
    simp_rw [he]
    rfl

end Curvature.Heat
