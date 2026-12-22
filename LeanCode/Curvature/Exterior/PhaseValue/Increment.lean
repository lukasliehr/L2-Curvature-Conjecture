import Curvature.Exterior.Momentum.Differentiation
import Curvature.Exterior.Momentum.Partition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Time increments at a fixed parameter

The last step of `st:fd094-2:phase-value` uses the scalar mean value
theorem after evaluating each parameter derivative on a fixed tuple.
Time derivatives are needed only in the open interval.
-/

open Filter Set
open scoped ContDiff Topology

namespace Curvature.Exterior.PhaseValue

open Optical.JetProducts (jet jet_le term)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S t b : ℝ} {m : ℕ} {U : Set E} {w : E} {f u : ℝ → E → ℝ}

private theorem scalar {F : ℝ → ℝ} (h₀ : F 0 = 0)
    (hc : ContinuousOn F (Icc 0 S))
    (hd : ∀ r ∈ Ioo 0 S, ∃ d, HasDerivAt F d r ∧ |d| ≤ b)
    (ht : t ∈ Icc 0 S) : |F t| ≤ t*b := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,h₀]
  have hf : DifferentiableOn ℝ F (Ioo 0 t) := by
    intro r hr
    obtain ⟨_,h',_⟩ := hd r (Ioo_subset_Ioo_right ht.2 hr)
    exact h'.differentiableAt.differentiableWithinAt
  obtain ⟨r, hr, he⟩ := exists_deriv_eq_slope F h (hc.mono (Icc_subset_Icc_right ht.2)) hf
  obtain ⟨d,hdr,hd'⟩ := hd r (Ioo_subset_Ioo_right ht.2 hr)
  rw [hdr.deriv, h₀, sub_zero, sub_zero] at he
  rw [← (eq_div_iff h.ne').mp he, abs_mul, abs_of_pos h, mul_comm]
  exact mul_le_mul_of_nonneg_left hd' h.le

/-- Local vanishing at the initial time handles the empty direction
tuple and all orders of the parameter derivative at once. -/
theorem increment (ho : IsOpen U) (hw : w ∈ U) (hs : S ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ b)
    (h₀ : ∀ y ∈ U, f 0 y = 0)
    (hc : ∀ j ≤ m, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      ContinuousOn (fun r => iteratedFDeriv ℝ j (f r) w v) (Icc 0 S))
    (hd : ∀ j ≤ m, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) → ∀ r ∈ Ioo 0 S,
      ∃ d, HasDerivAt (fun t => iteratedFDeriv ℝ j (f t) w v) d r ∧ |d| ≤ b)
    (ht : t ∈ Icc 0 S) : jet m (f t) w ≤ b := by
  have he : f 0 =ᶠ[𝓝 w] fun _ => 0 := (ho.eventually_mem hw).mono h₀
  refine jet_le fun j hj => Momentum.opNorm_le hb fun v hv => ?_
  have hz : iteratedFDeriv ℝ j (f 0) w v = 0 := by
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  rw [Real.norm_eq_abs]
  exact (scalar hz (hc j hj v hv) (hd j hj v hv) ht).trans
    (mul_le_of_le_one_left hb (ht.2.trans hs.2))

theorem increment_of_jet (ho : IsOpen U) (hw : w ∈ U) (hs : S ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ b)
    (h₀ : ∀ y ∈ U, f 0 y = 0)
    (hc : ∀ j ≤ m, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      ContinuousOn (fun r => iteratedFDeriv ℝ j (f r) w v) (Icc 0 S))
    (hd : ∀ j ≤ m, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) → ∀ r ∈ Ioo 0 S,
      HasDerivAt (fun t => iteratedFDeriv ℝ j (f t) w v) (iteratedFDeriv ℝ j (u r) w v) r)
    (hu : ∀ r ∈ Ioo 0 S, jet m (u r) w ≤ b)
    (ht : t ∈ Icc 0 S) : jet m (f t) w ≤ b := by
  refine increment ho hw hs hb h₀ hc (fun j hj v hv r hr => ⟨_,hd j hj v hv r hr,?_⟩) ht
  rw [← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ j (u r) w).unit_le_opNorm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hv)).trans ((term hj).trans (hu r hr))

/-- Smoothness up to the two faces gives continuity of the parameter
derivatives. The equation for the time derivative is only an interior one. -/
theorem increment_of_smooth (ho : IsOpen U) (hw : w ∈ U) (hs : S ∈ Ioc (0:ℝ) 1)
    (hb : 0 ≤ b) (h₀ : ∀ y ∈ U, f 0 y = 0)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × E => f z.1 z.2) (Icc 0 S ×ˢ U))
    (hd : ∀ r ∈ Ioo 0 S, ∀ y ∈ U, HasDerivAt (fun t => f t y) (u r y) r)
    (hu : ∀ r ∈ Ioo 0 S, jet m (u r) w ≤ b)
    (ht : t ∈ Icc 0 S) : jet m (f t) w ≤ b := by
  have hi := hf.mono (prod_mono Ioo_subset_Icc_self (Subset.refl U))
  exact increment_of_jet ho hw hs hb h₀
    (fun _ _ v _ => Momentum.continuous_parameter ho hf hw v)
    (fun _ _ v _ r hr => Momentum.derivative_parameter isOpen_Ioo ho hi hr hw (hd r hr) v)
    hu ht

end Curvature.Exterior.PhaseValue
