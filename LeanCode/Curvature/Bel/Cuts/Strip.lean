import Curvature.Bel.Cuts.Cutoffs
import Curvature.Bel.Cuts.Localization

/-!
# Integrable face terms on the derivative strip

Lemma 19.33 (`st:fe021-2:strip`). Only the localizing function
has a support assumed compact. The strip where the derivative of
the profile can be nonzero lies fully inside the smooth domain.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts.Cutoff

variable {ι : Type*} [Fintype ι] {d : Data ι} (C : Cutoff d) (i : ι) (m : ℕ)
    {c : ChartPoint → ℝ}

theorem strip_sub : strip d i m ⊆ d.W i := by
  intro x hx
  have hw := width_pos d.S i m
  exact d.nonpos i x hx.1 (hx.2.2.trans (by linarith))

theorem compact_K : IsCompact (C.K i m) := by
  have he : C.K i m = tsupport C.χ ∩ d.f i ⁻¹'
      Icc (-width d.S i m) (-width d.S i m / 2) := by
    ext x
    exact and_congr_right fun hx => by simp [strip,C.sub hx]
  rw [he]
  exact compact_inter_test C.compact d.openU C.sub (d.continuous i) isClosed_Icc

theorem K_sub : C.K i m ⊆ d.W i := inter_subset_right.trans (strip_sub i m)

theorem deriv_vanish {x : ChartPoint} (hx : x ∈ d.U) (h : x ∉ strip d i m) :
    deriv C.profile.θ (d.f i x / width d.S i m) = 0 := by
  apply C.profile.deriv_eq_zero
  intro he
  apply h
  have ha := (le_div_iff₀ (width_pos d.S i m)).mp he.1
  have hb := (div_le_iff₀ (width_pos d.S i m)).mp he.2
  exact ⟨hx,by linarith,by linarith⟩

theorem multiplier_nonneg (x : ChartPoint) (hx : x ∈ d.U) : 0 ≤ C.multiplier i m x :=
  mul_nonneg (mul_nonneg (C.nonneg x hx)
    (div_nonneg (C.profile.deriv_nonneg _) (width_pos _ _ _).le))
    (Finset.prod_nonneg fun j _ => C.factor_nonneg j m x)

theorem term_zero (c : ChartPoint → ℝ) (x : ChartPoint) (h : x ∉ C.K i m) :
    C.term i m c x = 0 := by
  by_cases hx : x ∈ tsupport C.χ
  · have hh := C.deriv_vanish i m (C.sub hx) (fun hs => h ⟨hx,hs⟩)
    simp [term,multiplier,hh]
  · simp [term,multiplier,image_eq_zero_of_notMem_tsupport hx]

theorem term_support (c : ChartPoint → ℝ) : tsupport (C.term i m c) ⊆ C.K i m :=
  closure_minimal (Function.support_subset_iff'.mpr (C.term_zero i m c)) (C.compact_K i m).isClosed

theorem continuous_factor : ContinuousOn (C.factor i m) d.U :=
  C.profile.smooth.continuous.comp_continuousOn ((d.continuous i).div_const _)

theorem continuous_multiplier : ContinuousOn (C.multiplier i m) d.U := by
  refine (C.smooth.continuousOn.mul ?_).mul ?_
  · exact (C.profile.continuous_deriv.comp_continuousOn
      ((d.continuous i).div_const _)).div_const _
  · exact continuousOn_finsetProd _ fun j _ => C.continuous_factor j m

theorem continuous_term (hc : ContinuousOn c (d.W i)) : Continuous (C.term i m c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ d.W i
  · exact ((C.continuous_multiplier i m).continuousAt
      (d.openU.mem_nhds (d.sub i hx))).mul (hc.continuousAt ((d.openW i).mem_nhds hx))
  · have h : x ∉ tsupport (C.term i m c) :=
      fun h => hx (C.K_sub i m (C.term_support i m c h))
    exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp h).symm

theorem integrable_term (hc : ContinuousOn c (d.W i)) : Integrable (C.term i m c) :=
  (C.continuous_term i m hc).integrable_of_hasCompactSupport
    ((C.compact_K i m).of_isClosed_subset (isClosed_tsupport _) (C.term_support i m c))

theorem integrableOn_term (hc : ContinuousOn c (d.W i)) : IntegrableOn (C.term i m c) d.U :=
  (C.integrable_term i m hc).integrableOn

end Curvature.Bel.Cuts.Cutoff
