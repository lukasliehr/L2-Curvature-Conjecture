import Curvature.Measure.Coarea.SlabDivergence.Spatial
import Curvature.Measure.Divergence.Parts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The divergence on a time interval times a Euclidean space

The coordinate step of `st:improve1:fixed:regions`. Let Z be a C¹ field on `[a,b] × E` which is
zero outside of a compact set in the second variable. The spatial part of the trace of DZ has zero
integral on every slice. By Fubini and the fundamental theorem on the time lines the time part
gives the difference of the time component at the two ends.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.ProductSlab.Regions

open Chart (traceL traceL_apply)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} {Z : ℝ × E → ℝ × E} {C : Set E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A function on `[a,b] × E` which is zero outside of a compact set in the second variable, is
integrable there if it is continuous. -/
theorem interval_integrable [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)}
    [IsFiniteMeasureOnCompacts μ] [SecondCountableTopology E] {f : ℝ × E → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) (hC : IsCompact C)
    (h₀ : ∀ t ∈ Icc a b, ∀ y ∉ C, f (t,y) = 0) : IntegrableOn f (Icc a b ×ˢ univ) μ := by
  have h₁ : IntegrableOn f (Icc a b ×ˢ C) μ :=
    (hf.mono (prod_mono_right (subset_univ C))).integrableOn_compact (isCompact_Icc.prod hC)
  refine h₁.of_forall_sdiff_eq_zero (measurableSet_Icc.prod .univ) fun z hz => ?_
  exact h₀ z.1 hz.1.1 z.2 fun hy => hz.2 ⟨hz.1.1,hy⟩

/-- **The divergence theorem on `[a,b] × E`.** -/
theorem interval_trace [MeasurableSpace E] [BorelSpace E] (hab : a < b)
    (hZ : ContDiffOn ℝ 1 Z (Icc a b ×ˢ univ)) (hC : IsCompact C)
    (h₀ : ∀ t ∈ Icc a b, ∀ y ∉ C, Z (t,y) = 0) :
    ∫ t in Ioo a b, ∫ y, traceL (fderiv ℝ Z (t,y)) =
      (∫ y, (Z (b,y)).1) - ∫ y, (Z (a,y)).1 := by
  let S : Set (ℝ × E) := Icc a b ×ˢ univ
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  let A : ℝ × E → (ℝ × E →L[ℝ] ℝ × E) := fderivWithin ℝ Z S
  have hA : ContinuousOn A S := hZ.continuousOn_fderivWithin hu le_rfl
  have hd {z : ℝ × E} (hz : z ∈ S) : HasFDerivWithinAt Z (A z) S z :=
    ((hZ z hz).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hA₀ {t : ℝ} (ht : t ∈ Icc a b) {y : E} (hy : y ∉ C) : A (t,y) = 0 := by
    have hn : Z =ᶠ[𝓝[S] (t,y)] fun _ => 0 := by
      have h₁ : (univ : Set ℝ) ×ˢ Cᶜ ∈ 𝓝 (t,y) :=
        (isOpen_univ.prod hC.isClosed.isOpen_compl).mem_nhds ⟨mem_univ _,hy⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁] with z hz h₂
      exact h₀ z.1 hz.1 z.2 h₂.2
    exact (hn.fderivWithin_eq (h₀ t ht y hy)).trans (fderivWithin_const_apply _)
  have he {t : ℝ} (ht : t ∈ Ioo a b) (y : E) : fderiv ℝ Z (t,y) = A (t,y) :=
    (fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)).symm
  let G (z : ℝ × E) : ℝ := (A z (1,0)).1
  let H (z : ℝ × E) : ℝ :=
    traceL ((ContinuousLinearMap.snd ℝ ℝ E).comp ((A z).comp (.inr ℝ ℝ E)))
  have hG : ContinuousOn G S := continuous_fst.comp_continuousOn (hA.clm_apply continuousOn_const)
  have hH : ContinuousOn H S := (traceL (E := E)).continuous.comp_continuousOn
    (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const))
  have hs (z : ℝ × E) : traceL (A z) = G z + H z :=
    Coarea.trace_split (A z).toLinearMap (LinearMap.fst ℝ ℝ E) (1,0) (LinearMap.inr ℝ ℝ E)
      (LinearMap.snd ℝ ℝ E) fun v => by simp
  have hl {f : ℝ × E → ℝ} (hf : ContinuousOn f S) (hf₀ : ∀ t ∈ Icc a b, ∀ y ∉ C, f (t,y) = 0)
      {t : ℝ} (ht : t ∈ Icc a b) : Integrable fun y => f (t,y) := by
    have h₁ : Continuous fun y => f (t,y) := continuousOn_univ.mp
      (hf.comp (Continuous.prodMk_right t).continuousOn fun y _ => ⟨ht,mem_univ y⟩)
    exact h₁.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hC fun y hy => hf₀ t ht y hy)
  have hG₀ (t) (ht : t ∈ Icc a b) (y) (hy : y ∉ C) : G (t,y) = 0 := by
    simp only [G,hA₀ ht hy]
    rfl
  have hH₀ (t) (ht : t ∈ Icc a b) (y) (hy : y ∉ C) : H (t,y) = 0 := by
    simp only [H,hA₀ ht hy,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,map_zero]
  have h₁ (t) (ht : t ∈ Ioo a b) :
      ∫ y, traceL (fderiv ℝ Z (t,y)) = ∫ y, G (t,y) := by
    have ht' := Ioo_subset_Icc_self ht
    have h₂ (y : E) : fderiv ℝ (fun y => (Z (t,y)).2) y =
        (ContinuousLinearMap.snd ℝ ℝ E).comp ((A (t,y)).comp (.inr ℝ ℝ E)) := by
      have h₃ : HasFDerivAt (fun y => Z (t,y)) ((A (t,y)).comp (.inr ℝ ℝ E)) y :=
        (hd ⟨ht',mem_univ y⟩).comp_hasFDerivAt (f := fun y => (t,y)) y
          (hasFDerivAt_prodMk_right t y) (.of_forall fun y => ⟨ht',mem_univ y⟩)
      exact h₃.snd.fderiv
    have h₄ : ∫ y, H (t,y) = 0 := by
      have h₅ : ContDiffOn ℝ 1 (fun y => (Z (t,y)).2) univ := contDiff_snd.comp_contDiffOn
        (hZ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ => ⟨ht',mem_univ y⟩)
      have h₆ := integral_trace_compact (stdOrthonormalBasis ℝ E) isOpen_univ hC (subset_univ C)
        h₅ fun y hy => by rw [h₀ t ht' y hy.2]; rfl
      rw [setIntegral_univ] at h₆
      simpa only [h₂] using h₆
    simp only [he ht,hs]
    rw [integral_add (hl hG hG₀ ht') (hl hH hH₀ ht'),h₄,add_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo h₁]
  have hi : Integrable (Function.uncurry fun t y => G (t,y))
      ((volume.restrict (Ioo a b)).prod volume) := by
    have h₂ := (interval_integrable (μ := volume) hG hC hG₀).mono_set
      (prod_mono_left (t := univ) Ioo_subset_Icc_self)
    rwa [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] at h₂
  have hj {t : ℝ} (ht : t ∈ Icc a b) : Integrable fun y => (Z (t,y)).1 :=
    hl (f := fun z => (Z z).1) (continuous_fst.comp_continuousOn hZ.continuousOn)
      (fun t ht y hy => by rw [h₀ t ht y hy]; rfl) ht
  rw [integral_integral_swap hi,← integral_sub (hj (right_mem_Icc.mpr hab.le))
    (hj (left_mem_Icc.mpr hab.le))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hc : ContinuousOn (fun t => (Z (t,y)).1) (Icc a b) := continuous_fst.comp_continuousOn
    (hZ.continuousOn.comp (Continuous.prodMk_left y).continuousOn fun t ht => ⟨ht,mem_univ y⟩)
  have hg : ContinuousOn (fun t => G (t,y)) (Icc a b) :=
    hG.comp (Continuous.prodMk_left y).continuousOn fun t ht => ⟨ht,mem_univ y⟩
  have hk : IntervalIntegrable (fun t => G (t,y)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hg.integrableOn_Icc
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc (fun t ht => by
    have h₃ := ((hd ⟨Ioo_subset_Icc_self ht,mem_univ y⟩).hasFDerivAt (prod_mem_nhds
      (Icc_mem_nhds ht.1 ht.2) univ_mem)).comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
    exact h₃.fst) hk
  rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo] at h₂
  exact h₂

end Curvature.ProductSlab.Regions
