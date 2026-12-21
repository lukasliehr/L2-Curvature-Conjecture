import Curvature.Sharp.Frame.Density.Leaf

/-!
# Comparing time suprema and integrating the varying plane density

Definition 23.29. The full closed interval has the same supremum
as its rational points and the same essential supremum for a
continuous time profile. No global maximum over the plane is used.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff
noncomputable section

namespace Curvature.Sharp.Frame

open Heat.Plane (Comparable)
variable {K T : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem time_essSup {f : ℝ → ℝ≥0∞} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) :
    essSup f (time T) = ⨆ t ∈ Icc 0 T, f t := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun t ht => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using le_iSup₂_of_le t ht le_rfl
  · have hh : f =ᵐ[time T] fun t => min (f t) (essSup f (time T)) :=
      (ENNReal.ae_le_essSup f).mono fun _ h => (min_eq_left h).symm
    exact min_eq_left_iff.mp
      ((Measure.eqOn_Icc_of_ae_eq volume hT.ne hh hf (hf.inf continuousOn_const)) ht).symm

theorem time_rational {f : ℝ → ℝ≥0∞} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) :
    (⨆ t ∈ Icc 0 T, f t) = ⨆ q : ℚ, ⨆ _ : (q:ℝ) ∈ Icc 0 T, f q := by
  let a := ⨆ q : ℚ, ⨆ _ : (q:ℝ) ∈ Icc 0 T, f q
  have he : EqOn f (fun t => min (f t) a) (Ioo 0 T) := by
    intro t ht
    apply Eq.symm
    apply min_eq_left
    by_contra! h
    have hu := (hf.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds
      (lt_mem_nhds h)
    have hq : t ∈ closure (Set.range (fun q : ℚ => (q:ℝ))) := Rat.denseRange_cast _
    obtain ⟨y,⟨hy,hh⟩,q,rfl⟩ := mem_closure_iff_nhds.mp hq _
      (inter_mem (Icc_mem_nhds ht.1 ht.2) hu)
    exact (show a < f q from hh).not_ge (le_iSup₂_of_le q hy le_rfl)
  have he' : EqOn f (fun t => min (f t) a) (Icc 0 T) :=
    he.of_subset_closure hf (hf.inf continuousOn_const) Ioo_subset_Icc_self
      (closure_Ioo hT.ne).symm.subset
  exact le_antisymm (iSup₂_le fun _ h => min_eq_left_iff.mp (he' h).symm)
    (iSup₂_le fun q h => le_iSup₂_of_le (q:ℝ) h le_rfl)

theorem measurable_timeSup {f : ℝ × X → ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) :
    Measurable (fun x => ⨆ t ∈ Icc 0 T, ENNReal.ofReal (f (t,x))) := by
  have he (x : X) := time_rational (f := fun t => ENNReal.ofReal (f (t,x))) hT
    (ENNReal.continuous_ofReal.comp_continuousOn (hf.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,trivial⟩)))
  simp_rw [he]
  refine Measurable.iSup fun q => Measurable.iSup fun hq => ?_
  have hc : Continuous (fun x => f (q,x)) := continuousOn_univ.mp
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hq,trivial⟩))
  exact hc.measurable.ennreal_ofReal

variable (P : ℝ → Comparable K)
    (hm : ContDiffOn ℝ ∞ (fun z : ℝ × X => (P z.1).g z.2) (Icc 0 T ×ˢ univ))

include hm
theorem density_smooth :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => (P z.1).ρ z.2) (Icc 0 T ×ˢ univ) := by
  have he (i j : Fin 2) : ContDiffOn ℝ ∞
      (fun z : ℝ × X => (P z.1).matrix z.2 i j) (Icc 0 T ×ˢ univ) :=
    (hm.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  refine ContDiffOn.sqrt ?_ (fun z _ => ((P z.1).det_pos z.2).ne')
  simp only [Matrix.det_fin_two]
  exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))

theorem density_integral {f : ℝ × X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂slabMeasure T P) = ∫⁻ t, ∫⁻ x, f (t,x) ∂(P t).μ ∂time T := by
  let ρ := fun z : ℝ × X => ENNReal.ofReal ((P z.1).ρ z.2)
  have hr : AEMeasurable ρ (slab T) := by
    rw [slab,time,Measure.restrict_prod_eq_prod_univ]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (density_smooth P hm).continuousOn).aemeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  rw [slabMeasure,densityMeasure,lintegral_withDensity_eq_lintegral_mul₀ hr hf.aemeasurable,
    slab,lintegral_prod _ (hr.mul hf.aemeasurable)]
  refine lintegral_congr_ae (.of_forall fun t => ?_)
  exact (lintegral_withDensity_eq_lintegral_mul volume
    (P t).density_smooth.continuous.measurable.ennreal_ofReal
    (hf.comp (measurable_const.prodMk measurable_id))).symm

end Curvature.Sharp.Frame
