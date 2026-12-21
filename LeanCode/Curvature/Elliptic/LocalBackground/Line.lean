import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lipschitz restrictions to a line

`st:fm011-1:lipschitz-line`. Set the derivative to zero outside the
interior. Almost-everywhere differentiability on the line holds
for finite-dimensional targets. Apply the real absolute-continuity
identity after every continuous linear functional.
-/

open Filter MeasureTheory Set
open scoped NNReal Interval Topology
noncomputable section

namespace Curvature.Elliptic.LocalBackground

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ → E} {I : Set ℝ} {K : ℝ≥0}

/-- The domain need only contain the compact intervals used in the formula. -/
theorem lipschitz_line (h : LipschitzOnWith K f I) :
    ∃ g : ℝ → E, StronglyMeasurable g ∧ (∀ t, ‖g t‖ ≤ K) ∧
      (∀ᵐ t ∂volume.restrict (interior I), HasDerivAt f (g t) t) ∧
      ∀ a b, a ≤ b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval f a b ∧
        IntervalIntegrable g volume a b ∧ f b - f a = ∫ t in a..b, g t := by
  letI := FiniteDimensional.complete ℝ E
  let g := (interior I).indicator (deriv f)
  have hm : StronglyMeasurable g := (stronglyMeasurable_deriv f).indicator isOpen_interior.measurableSet
  have hb (t) : ‖g t‖ ≤ K := by
    by_cases ht : t ∈ interior I
    · rw [show g t = deriv f t from indicator_of_mem ht _]
      exact norm_deriv_le_of_lipschitzOn (mem_interior_iff_mem_nhds.mp ht) h
    · simp [g,ht]
  have hd : ∀ᵐ t ∂volume.restrict (interior I), HasDerivAt f (g t) t := by
    rw [ae_restrict_iff' isOpen_interior.measurableSet]
    filter_upwards [h.ae_differentiableWithinAt_of_mem_real] with t ht ht'
    rw [show g t = deriv f t from indicator_of_mem ht' _]
    exact ((ht (interior_subset ht')).differentiableAt
      (mem_interior_iff_mem_nhds.mp ht')).hasDerivAt
  refine ⟨g,hm,hb,hd,fun a b hab hi => ?_⟩
  have hl := h.mono (show uIcc a b ⊆ I by rwa [uIcc_of_le hab])
  have hg : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (integrableOn_const (C := (K : ℝ)) (μ := volume) (s := Icc a b)
      isCompact_Icc.measure_lt_top.ne).mono'
      hm.aestronglyMeasurable (.of_forall hb)
  refine ⟨hl.absolutelyContinuousOnInterval, hg, ?_⟩
  have hsub : Ioo a b ⊆ interior I := interior_maximal (Ioo_subset_Icc_self.trans hi) isOpen_Ioo
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L => ?_
  have hL := (L.lipschitz.comp_lipschitzOnWith hl).absolutelyContinuousOnInterval
  rw [← L.intervalIntegral_comp_comm hg, map_sub]
  refine hL.integral_deriv_eq_sub.symm.trans ?_
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← restrict_Ioo_eq_restrict_Icc]
  exact integral_congr_ae ((hd.filter_mono
    (ae_mono (Measure.restrict_mono_set _ hsub))).mono fun t ht =>
      (L.hasFDerivAt.comp_hasDerivAt t ht).deriv)

/-- Explicit Borel representative, with an ordinary real Lipschitz constant. -/
theorem lipschitz_representative [MeasurableSpace E] [BorelSpace E]
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x ∈ I, ∀ y ∈ I, ‖f x - f y‖ ≤ C * |x - y|) :
    ∃ g : ℝ → E, Measurable g ∧ (∀ t, ‖g t‖ ≤ C) ∧
      (∀ᵐ t ∂volume.restrict (interior I), HasDerivAt f (g t) t) ∧
      ∀ a b, a ≤ b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval f a b ∧
        IntervalIntegrable g volume a b ∧ f b - f a = ∫ t in a..b, g t := by
  have hl : LipschitzOnWith ⟨C,hc⟩ f I := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm,Real.dist_eq]
    exact h x hx y hy
  obtain ⟨g,hm,hb,hd,hi⟩ := lipschitz_line hl
  exact ⟨g,hm.measurable,hb,hd,hi⟩

end Curvature.Elliptic.LocalBackground
