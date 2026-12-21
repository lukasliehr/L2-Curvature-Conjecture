import Curvature.Bel.Cuts.ChartLimit.Basic

/-!
# Measurability and domination on the rescaled chart

For `st:fd021-1:chart-limit` the support of the amplitude projects to
one fixed compact subset of three-space. Its indicator times a constant
and the normalized derivative is integrable on the product.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Bel.Cuts.ChartLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Profile) (S : Set ι) (i : ι)
    {U K : Set ChartPoint} {a : ChartPoint → ℝ} {g : ι → ChartPoint → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_Z (hU : IsOpen U) (hg : ∀ j, j ≠ i → ContinuousOn (g j) U) :
    MeasurableSet (Z U g i) := by
  let V := ⋃ j : ι, ⋃ (_ : j ≠ i), U ∩ (g j) ⁻¹' Iio 0
  have ho : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun hj =>
    (hg _ hj).isOpen_inter_preimage hU isOpen_Iio
  have he : Z U g i = (fun y : ChartSpace => ((0 : ℝ),y)) ⁻¹' (U \ V) := by
    ext y
    simp only [Z,V,mem_setOf_eq,mem_preimage,Set.mem_sdiff,mem_iUnion,mem_inter_iff,mem_Iio]
    exact and_congr_right fun hy => by simp [hy]
  rw [he]
  exact (hU.measurableSet.diff ho.measurableSet).preimage (measurable_const.prodMk measurable_id)

omit [Fintype ι] [DecidableEq ι] in
/-- The limiting slice is integrable even when the spatial chart is
unbounded. Only the compact projection of the support contributes. -/
theorem integrable_Z (hU : IsOpen U) (ha : ContinuousOn a U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hs : ∀ p ∈ U, p ∉ K → a p = 0)
    (hg : ∀ j, j ≠ i → ContinuousOn (g j) U) :
    IntegrableOn (fun y => a (0,y)) (Z U g i) volume := by
  classical
  have hz := measurable_Z i hU hg
  have hc : ContinuousOn (fun y => a (0,y)) (Z U g i) :=
    ha.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy.1)
  apply (integrable_indicator_iff hz).mp
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (ha.mono hKU)
  let Y := Prod.snd '' K
  have hY : IsCompact Y := hK.image continuous_snd
  have hi : Integrable (Y.indicator (fun _ => max C 0)) volume :=
    (integrable_indicator_iff hY.measurableSet).mpr (integrableOn_const hY.measure_lt_top.ne)
  refine hi.mono' (hc.measurable_piecewise continuousOn_const hz).aestronglyMeasurable ?_
  filter_upwards with y
  have hn : 0 ≤ Y.indicator (fun _ => max C 0) y :=
    indicator_nonneg (fun _ _ => le_max_right _ _) _
  by_cases hy : y ∈ Z U g i
  · rw [indicator_of_mem hy]
    by_cases hk : ((0:ℝ),y) ∈ K
    · rw [indicator_of_mem (show y ∈ Y from ⟨_,hk,rfl⟩)]
      exact (hC _ hk).trans (le_max_left _ _)
    · rw [hs _ hy.1 hk,norm_zero]
      exact hn
  · rw [indicator_of_notMem hy,norm_zero]
    exact hn

private theorem measurable_zero {f : ChartPoint → ℝ} (hc : ContinuousOn f U)
    (ho : IsOpen U) : Measurable (U.indicator f) := by
  classical
  exact hc.measurable_piecewise continuousOn_const ho.measurableSet

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_main (hU : IsOpen U) (ha : ContinuousOn a U) (m : ℕ) :
    Measurable (mainTerm P S i U a m) :=
  measurable_zero ((P.continuous_deriv.comp continuous_fst).continuousOn.mul
    (ha.comp (continuous_stretch S i m).continuousOn (mapsTo_preimage _ _)))
    (hU.preimage (continuous_stretch S i m))

theorem measurable_integrand (hU : IsOpen U) (ha : ContinuousOn a U)
    (hg : ∀ j, j ≠ i → ContinuousOn (g j) U) (m : ℕ) :
    Measurable (integrand P S i U a g m) := by
  refine measurable_zero (((P.continuous_deriv.comp continuous_fst).continuousOn.mul
    (ha.comp (continuous_stretch S i m).continuousOn (mapsTo_preimage _ _))).mul ?_)
    (hU.preimage (continuous_stretch S i m))
  exact continuousOn_finsetProd _ fun j hj =>
    P.smooth.continuous.comp_continuousOn (((hg j (Finset.mem_erase.mp hj).1).comp
      (continuous_stretch S i m).continuousOn (mapsTo_preimage _ _)).div_const _)

theorem measurable_upper (hU : IsOpen U) (ha : ContinuousOn a U)
    (hg : ∀ j, j ≠ i → ContinuousOn (g j) U) (m : ℕ) :
    Measurable (upper P S i U a g m) := by
  classical
  by_cases hi : i ∈ S
  · rw [upper_selected _ _ _ _ _ _ hi]
    exact measurable_integrand P S i hU ha hg _
  · rw [upper,if_neg hi]
    exact Measurable.piecewise ((measurable_Z i hU hg).preimage measurable_snd)
      (measurable_main P S i hU ha _) (measurable_integrand P S i hU ha hg _)

omit [Fintype ι] [DecidableEq ι] in
theorem majorant (ha : ContinuousOn a U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hs : ∀ p ∈ U, p ∉ K → a p = 0) :
    ∃ b : ChartPoint → ℝ, Integrable b ∧ ∀ m p, |mainTerm P S i U a m p| ≤ b p := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (ha.mono hKU)
  let Y := Prod.snd '' K
  have hY : IsCompact Y := hK.image continuous_snd
  let A := Y.indicator (fun _ => max C 0)
  have hi : Integrable A volume :=
    (integrable_indicator_iff hY.measurableSet).mpr (integrableOn_const hY.measure_lt_top.ne)
  refine ⟨fun p => deriv P.θ p.1 * A p.2,P.integrable.mul_prod hi,fun m p => ?_⟩
  have hn : 0 ≤ deriv P.θ p.1 * A p.2 :=
    mul_nonneg (P.deriv_nonneg _) (indicator_nonneg (fun _ _ => le_max_right _ _) _)
  by_cases hp : p ∈ stretch S i m ⁻¹' U
  · rw [mainTerm,indicator_of_mem hp,abs_mul,abs_of_nonneg (P.deriv_nonneg _)]
    by_cases hk : stretch S i m p ∈ K
    · have hy : p.2 ∈ Y := ⟨_,hk,rfl⟩
      have hh : A p.2 = max C 0 := indicator_of_mem hy _
      change _ ≤ deriv P.θ p.1 * A p.2
      rw [hh]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _).symm.le.trans ((hC _ hk).trans (le_max_left _ _)))
        (P.deriv_nonneg _)
    · rw [hs _ hp hk,abs_zero,mul_zero]
      exact hn
  · rw [mainTerm,indicator_of_notMem hp,abs_zero]
    exact hn

theorem integrable (hU : IsOpen U) (ha : ContinuousOn a U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hs : ∀ p ∈ U, p ∉ K → a p = 0)
    (hg : ∀ j, j ≠ i → ContinuousOn (g j) U) (m : ℕ) :
    Integrable (integrand P S i U a g m) := by
  obtain ⟨b,hb,hb'⟩ := majorant P S i ha hK hKU hs
  refine hb.mono' (measurable_integrand P S i hU ha hg m).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_le_main P S i m p).trans (hb' m p)

end Curvature.Bel.Cuts.ChartLimit
