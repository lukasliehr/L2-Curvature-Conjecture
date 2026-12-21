import Curvature.Wave.Background.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Integral Gronwall with integrable forcing

Lemmas `st:fm030-1:gronwall` and `st:xb-030:gronwall-right`. For a fixed
final time use the total forcing on that prefix as a constant in the
differentiable comparison function. Reflection preserves the restricted
integrability and almost-everywhere nonnegativity hypotheses.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus

variable {a b T A B : ℝ} {y f : ℝ → ℝ}

/-- The bound includes a singleton interval. No sign requirement on
the comparison function or initial constant is necessary. -/
theorem forced_gronwall (hB : 0 ≤ B) (hy : ContinuousOn y (Icc 0 T))
    (hf : IntegrableOn f (Icc 0 T)) (hn : 0 ≤ᵐ[volume.restrict (Icc 0 T)] f)
    (he : ∀ s ∈ Icc 0 T, y s ≤ A + ∫ r in (0:ℝ)..s, f r + B*y r) :
    ∀ t ∈ Icc 0 T, y t ≤ Real.exp (B*t) * (A + ∫ r in (0:ℝ)..t, f r) := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simpa using he 0 ht
  let C := A + ∫ r in (0:ℝ)..t, f r
  let z (s : ℝ) := C + B * ∫ r in (0:ℝ)..s, y r
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hfi : IntervalIntegrable f volume 0 t :=
    IntegrableOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hf.mono_set hs)
  have hz (s) (hst : s ∈ Icc 0 t) : y s ≤ z s := by
    have hu : Icc (0:ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hst.2
    have hh := he s (hs hst)
    have hfi' := hfi.mono_set (show uIcc (0:ℝ) s ⊆ uIcc 0 t by
      rwa [uIcc_of_le hst.1,uIcc_of_le ht.1])
    rw [intervalIntegral.integral_add (g := fun r => B*y r) hfi' ((continuousOn_const.mul
      (hy.mono (hu.trans hs))).intervalIntegrable_of_Icc hst.1),
      intervalIntegral.integral_const_mul,← add_assoc] at hh
    exact hh.trans (add_le_add_left (add_le_add_right
      (intervalIntegral.integral_mono_interval le_rfl hst.1 hst.2
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hs) hn) hfi) _) _)
  let D (s : ℝ) := Real.exp (-B*s) * z s
  have hp := (Wave.continuous_primitive h (hy.mono hs)).2
  have hd (s) (hst : s ∈ Icc 0 t) :
      HasDerivWithinAt D (B * Real.exp (-B*s) * (y s - z s)) (Icc 0 t) s := by
    have h₁ := ((hasDerivAt_id' s).const_mul (-B)).exp
    have h₂ := ((hp s hst).const_mul B).const_add C
    convert! h₁.hasDerivWithinAt.mul h₂ using 1
    unfold z
    ring
  have ha : AntitoneOn D (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hu => (hd s hu).continuousWithinAt)
      (fun s hu => (hd _ (interior_subset hu)).differentiableWithinAt.mono interior_subset) ?_
    intro s hu
    rw [((hd _ (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hB (Real.exp_pos _).le)
      (sub_nonpos.mpr (hz s (interior_subset hu)))
  have h₀ : D 0 = C := by simp [D,z]
  have hb : Real.exp (-B*t) * z t ≤ C :=
    (ha (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1).trans_eq h₀
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hb
  exact (hz _ (right_mem_Icc.mpr ht.1)).trans hb

theorem forced_gronwall_right (hB : 0 ≤ B) (hy : ContinuousOn y (Icc a b))
    (hf : IntegrableOn f (Icc a b)) (hn : 0 ≤ᵐ[volume.restrict (Icc a b)] f)
    (he : ∀ s ∈ Icc a b, y s ≤ A + ∫ r in s..b, f r + B*y r) :
    ∀ t ∈ Icc a b, y t ≤ Real.exp (B*(b-t)) * (A + ∫ r in t..b, f r) := by
  let R := fun s : ℝ => b-s
  have hr : R ⁻¹' Icc a b = Icc 0 (b-a) := by
    ext s
    simp only [mem_preimage,mem_Icc,R]
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  have hm : MapsTo R (Icc 0 (b-a)) (Icc a b) := hr.symm.subset
  have hp : MeasurePreserving R (volume.restrict (Icc 0 (b-a))) (volume.restrict (Icc a b)) := by
    rw [← hr]
    exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) b).restrict_preimage measurableSet_Icc
  have hc : ContinuousOn (y ∘ R) (Icc 0 (b-a)) :=
    hy.comp (continuous_const.sub continuous_id).continuousOn hm
  have hi : IntegrableOn (f ∘ R) (Icc 0 (b-a)) := hp.integrable_comp_of_integrable hf
  have h₀ : 0 ≤ᵐ[volume.restrict (Icc 0 (b-a))] (f ∘ R) :=
    hp.quasiMeasurePreserving.ae hn
  have h (s) (hs : s ∈ Icc 0 (b-a)) :
      (y ∘ R) s ≤ A + ∫ r in (0:ℝ)..s, (f ∘ R) r + B*(y ∘ R) r := by
    simp only [Function.comp_apply,R]
    rw [intervalIntegral.integral_comp_sub_left (fun x => f x + B*y x) b,sub_zero]
    exact he _ (hm hs)
  intro t ht
  have H := forced_gronwall hB hc hi h₀ h (b-t) ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 b⟩
  simpa only [R,Function.comp_def,intervalIntegral.integral_comp_sub_left,sub_zero,sub_sub_cancel]
    using H

end Curvature.Calculus
