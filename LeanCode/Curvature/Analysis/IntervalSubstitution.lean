import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Substitution on a compact real interval

Part 7, Lemma 36.6 (`st:xb-039:interval-substitution`). Both orientations
use the same inverse on the unordered open image interval. Only interior
derivatives enter the proof. Values of the extensions outside the two
intervals are immaterial.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Curvature.IntervalSubstitution

variable {a b : ℝ} {u d : ℝ → ℝ}

section Interval
variable (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (d t) t)
    (hs : (∀ t ∈ Ioo a b, 0 < d t) ∨ (∀ t ∈ Ioo a b, d t < 0))
include hu hd hs

theorem monotone : StrictMonoOn u (Icc a b) ∨ StrictAntiOn u (Icc a b) := by
  rcases hs with h | h
  · left
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hu ?_
    rw [interior_Icc]
    exact fun t ht => (hd t ht).deriv.symm ▸ h t ht
  · right
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hu ?_
    rw [interior_Icc]
    exact fun t ht => (hd t ht).deriv.symm ▸ h t ht

include hab

theorem bijection :
    InjOn u (Icc a b) ∧ BijOn u (Ioo a b) (uIoo (u a) (u b)) := by
  have hi : InjOn u (Icc a b) :=
    (monotone hu hd hs).elim StrictMonoOn.injOn StrictAntiOn.injOn
  have he : u '' Ioo a b = uIoo (u a) (u b) := by
    rcases monotone hu hd hs with h | h
    · rw [hu.image_Ioo_of_strictMonoOn hab h, uIoo_of_le
        (h.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)]
    · rw [hu.image_Ioo_of_strictAntiOn hab h, uIoo_of_ge
        (h.antitoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)]
  rw [← he]
  exact ⟨hi, (hi.mono Ioo_subset_Icc_self).bijOn_image⟩

end Interval

/-- Continuity of the inverse at interior image points follows by avoiding
the compact image of the complement of a neighbourhood. -/
private theorem continuous_inverse {w : ℝ → ℝ} {J : Set ℝ}
    (hu : ContinuousOn u (Icc a b)) (hi : InjOn u (Icc a b))
    (ho : IsOpen J) (hw : MapsTo w J (Ioo a b)) (hr : RightInvOn w u J)
    {v : ℝ} (hv : v ∈ J) : ContinuousAt w v := by
  refine tendsto_def.mpr fun s hs => ?_
  let K := Icc a b \ interior s
  have hc : IsClosed (u '' K) :=
    ((isCompact_Icc.diff isOpen_interior).image_of_continuousOn (hu.mono sdiff_subset)).isClosed
  have hn : v ∈ (u '' K)ᶜ := by
    rintro ⟨x, ⟨hx, hx'⟩, he⟩
    have he' := hi hx (Ioo_subset_Icc_self (hw hv)) (he.trans (hr hv).symm)
    exact hx' (he'.symm ▸ mem_interior_iff_mem_nhds.mpr hs)
  filter_upwards [hc.isOpen_compl.mem_nhds hn, ho.mem_nhds hv] with y hy hyJ
  change w y ∈ s
  apply interior_subset
  exact by_contra fun h => hy ⟨w y, ⟨Ioo_subset_Icc_self (hw hyJ), h⟩, hr hyJ⟩

section Interval
variable (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (d t) t)
    (hs : (∀ t ∈ Ioo a b, 0 < d t) ∨ (∀ t ∈ Ioo a b, d t < 0))

include hab hu hd hs

theorem inverse :
    let J := uIoo (u a) (u b)
    let w := Function.invFunOn u (Ioo a b)
    InvOn w u (Ioo a b) J ∧ BijOn w J (Ioo a b) ∧
    ∀ v ∈ J, 0 < |d (w v)| ∧ HasDerivAt w (d (w v))⁻¹ v := by
  intro J w
  obtain ⟨hi, hb⟩ := bijection hab hu hd hs
  have hinv := hb.invOn_invFunOn
  have hw : BijOn w J (Ioo a b) := hb.symm hinv.symm
  refine ⟨hinv, hw, fun v hv => ?_⟩
  have ho : IsOpen J := isOpen_Ioo
  have hc := continuous_inverse hu hi ho hw.mapsTo hinv.2 hv
  have hm := hw.mapsTo hv
  have hn : d (w v) ≠ 0 := hs.elim (fun h => (h _ hm).ne') (fun h => (h _ hm).ne)
  exact ⟨abs_pos.mpr hn, HasDerivAt.of_local_left_inverse hc (hd _ hm) hn
    (Filter.eventually_of_mem (ho.mem_nhds hv) fun _ hx => hinv.2 hx)⟩

theorem lintegral (h : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc a b, h (u t)) =
      ∫⁻ v in uIoo (u a) (u b), h v / ENNReal.ofReal |d (Function.invFunOn u (Ioo a b) v)| := by
  let J := uIoo (u a) (u b)
  let w := Function.invFunOn u (Ioo a b)
  obtain ⟨hinv, hw, hw'⟩ := inverse hab hu hd hs
  have hm : MeasurableSet J := measurableSet_Ioo
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (f := w) (f' := fun v => (d (w v))⁻¹)
    hm (fun v hv => (hw' v hv).2.hasDerivWithinAt) hw.injOn (fun t => h (u t))
  rw [hw.image_eq] at he
  rw [← restrict_Ioo_eq_restrict_Icc, he]
  apply setLIntegral_congr_fun hm
  intro v hv
  dsimp only
  rw [hinv.2 hv, abs_inv, ENNReal.ofReal_inv_of_pos (hw' v hv).1, div_eq_mul_inv, mul_comm]

theorem lintegral_le {c : ℝ} (hc : 0 < c) (hl : ∀ t ∈ Ioo a b, c ≤ |d t|)
    (h : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc a b, h (u t)) ≤
      (ENNReal.ofReal c)⁻¹ * ∫⁻ v in u '' Icc a b, h v := by
  let J := uIoo (u a) (u b)
  have hJ : J ⊆ u '' Icc a b := by
    rw [show J = u '' Ioo a b from (bijection hab hu hd hs).2.image_eq.symm]
    exact image_mono Ioo_subset_Icc_self
  rw [lintegral hab hu hd hs, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')]
  refine le_trans ?_ (lintegral_mono_set hJ)
  refine setLIntegral_mono' (show MeasurableSet J from measurableSet_Ioo) fun v hv => ?_
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_left (ENNReal.inv_le_inv.mpr
    (ENNReal.ofReal_le_ofReal (hl _ ((inverse hab hu hd hs).2.1.mapsTo hv)))) _

end Interval

/-- Both sides of the substitution formula vanish on a singleton. -/
theorem singleton (a : ℝ) (u d : ℝ → ℝ) (h : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc a a, h (u t)) = 0 ∧
      (∫⁻ v in uIoo (u a) (u a), h v / ENNReal.ofReal |d (Function.invFunOn u (Ioo a a) v)|) = 0 := by
  simp

end Curvature.IntervalSubstitution
