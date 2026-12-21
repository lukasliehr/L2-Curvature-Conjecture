import Curvature.Fourier.TimeSlices.Representative
import Mathlib.Analysis.Complex.Basic

/-!
# Bilinear time rule for Banach-valued primitives

The two triangles in the square are treated by a single Fubini
argument. The result holds for real-linear maps to any complete
real normed target before imposing Hermitian symmetry.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions ComplexConjugate
noncomputable section

namespace Curvature.Heat
open Fourier.TimeSlices (length triangle interval_eq interval_integrable WeakTime Represents representative)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a b s t : ℝ} {U g : ℝ → X}
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : X →L[ℝ] X →L[ℝ] E)

omit [CompleteSpace X] in
theorem time_test_integrable (hg : Integrable g (length a b))
    (hU : ContinuousOn U (Icc a b)) : Integrable (fun r => L (g r) (U r)) (length a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hU
  have hm := (hU.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    (μ := volume)
  refine ((hg.norm.const_mul ‖L‖).mul_const C).mono'
    (L.continuous₂.comp_aestronglyMeasurable (hg.1.prodMk hm)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hC r (Ioo_subset_Icc_self hr))
    (by positivity))

theorem time_product [CompleteSpace E] (hab : a ≤ b) (hg : Integrable g (length a b))
    (hU : ContinuousOn U (Icc a b))
    (hp : ∀ t ∈ Icc a b, U t = U a + ∫ r in a..t, g r) :
    L (U b) (U b) - L (U a) (U a) =
      (∫ t in a..b, L (g t) (U t)) + ∫ t in a..b, L (U t) (g t) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have h (s : ℝ) (hs : s ∈ Icc a b) : (∫ r in a..s, g r) = U s - U a := by
    rw [hp s hs,add_sub_cancel_left]
  have h' (s : ℝ) (hs : s ∈ Icc a b) : (∫ r in s..b, g r) = U b - U s := by
    rw [hp b hb,hp s hs,add_sub_add_left_eq_sub]
    exact (sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable hg ha hs) (interval_integrable hg hs hb)).symm).symm
  have ht := triangle (f := fun t r => L (g t) (g r))
    (Fourier.TimeSlices.integrable_pair L hg hg)
  have he : (∫ r, L (g r) (U r) - L (g r) (U a) ∂length a b) =
      ∫ r, L (U b) (g r) - L (U r) (g r) ∂length a b := by
    refine Eq.trans ?_ (ht.trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hs := Ioo_subset_Icc_self hr
      rw [(L (g r)).intervalIntegral_comp_comm (interval_integrable hg ha hs),h r hs,map_sub]
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hs := Ioo_subset_Icc_self hr
      change (∫ s in r..b, L.flip (g r) (g s)) = _
      rw [(L.flip (g r)).intervalIntegral_comp_comm (interval_integrable hg hs hb),h' r hs,map_sub]
      rfl
  have hu := time_test_integrable L hg hU
  have hv := time_test_integrable L.flip hg hU
  erw [integral_sub hu ((L.flip (U a)).integrable_comp hg),
    integral_sub ((L (U b)).integrable_comp hg) hv,
    (L.flip (U a)).integral_comp_comm hg,(L (U b)).integral_comp_comm hg,
    (interval_eq (f := g) hab).symm.trans (h b hb)] at he
  rw [interval_eq hab,interval_eq hab]
  simp only [ContinuousLinearMap.flip_apply,map_sub] at he
  rw [← sub_add_cancel (∫ t, L (g t) (U t) ∂length a b)
      (L (U b) (U a) - L (U a) (U a)),he]
  abel

end Curvature.Heat
