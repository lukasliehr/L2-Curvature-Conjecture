import Curvature.Measure.Coarea.Localization
import Curvature.ProductSlab.Regions.Data
import Curvature.ProductSlab.Regions.Divergence
import Curvature.ProductSlab.Regions.Interval
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The divergence theorem on a whole subslab

The whole region of `st:improve1:fixed:regions`. For a smooth current J on `[r,s] × Σ` with compact
support the integral of the divergence is the difference of the fluxes `-𝐠(J,T) = nJ⁰` through the
two caps. A partition of unity on Σ reduces this to one chart. There the density
`ρ = n√det g` turns the divergence into `∂_a(ρJ^a)`, which is integrated on `[r,s] × ℝ³`.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab.NormalProduct

open Chart (traceL)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (sliceVolume sliceVolume_eq sliceVolume_properties smooth_continuousOn
  lapse_aemeasurable)
open Optical.Slab (side coord)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {P : NormalProduct E M}

/-- A continuous function with compact support is integrable on a slice. -/
theorem integrable_slice [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    {F : M → ℝ} (hF : Continuous F) {C : Set M} (hC : IsCompact C) (h₀ : ∀ x ∉ C, F x = 0)
    (t : ℝ) : Integrable F (sliceVolume P.slab t) := by
  have := (sliceVolume_properties P.slab t).1
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hC h₀)

namespace Region

variable (R : P.Region)

/-- The subslab `[r,s] × Σ`, with derivatives from one side at the two caps. -/
def slab : NormalSlab (Time.Domain.closedInterval R.lt) E M := P.slab.subslab R.interval_subset

/-- The set `[r,s] × Σ`. -/
def strip : Set (ℝ × M) := Icc R.r R.s ×ˢ univ

/-- The divergence on the subslab is that of the product at the times between the caps. -/
theorem slab_divergence {Y : ℝ × M → ℝ × E} {p : ℝ × M} (hp : p.1 ∈ Ioo R.r R.s) :
    R.slab.currentDivergence Y p = P.slab.currentDivergence Y p :=
  P.slab.subslab_divergence R.interval_subset (by
    change p.1 ∈ interior (Icc R.r R.s)
    rwa [interior_Icc])

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] in
theorem strip_measurable : MeasurableSet R.strip := measurableSet_Icc.prod .univ

/-- A continuous function on `[r,s] × Σ` with compact support is integrable. -/
theorem integrable_strip {F : ℝ × M → ℝ} (hF : ContinuousOn F R.strip) {K : Set (ℝ × M)}
    (hK : IsCompact K) (h₀ : ∀ p ∈ R.strip, p ∉ K → F p = 0) : IntegrableOn F R.strip P.dV := by
  have := P.locally_finite.2
  have hc : IsClosed R.strip := isClosed_Icc.prod isClosed_univ
  have h₁ : IntegrableOn F (K ∩ R.strip) P.dV :=
    (hF.mono inter_subset_right).integrableOn_compact (hK.inter_right hc)
  refine h₁.of_forall_sdiff_eq_zero R.strip_measurable fun p hp => ?_
  exact h₀ p hp.1 fun h => hp.2 ⟨h,hp.1⟩

/-- Integration on `[r,s] × Σ` with `dV = n dt dμ_t`. -/
theorem integral_strip {F : ℝ × M → ℝ} (hF : IntegrableOn F R.strip P.dV) :
    ∫ p in R.strip, F p ∂P.dV = ∫ t in Ioo R.r R.s, ∫ x, P.slab.n (t,x) * F (t,x)
      ∂sliceVolume P.slab t := by
  have hm : AEMeasurable (fun p => ENNReal.ofReal (P.slab.n p)) (P.joint.restrict R.strip) :=
    (lapse_aemeasurable P.slab).restrict
  have ht : ∀ᵐ p ∂P.joint.restrict R.strip, ENNReal.ofReal (P.slab.n p) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hn : ∀ᵐ p ∂P.joint.restrict R.strip,
      (ENNReal.ofReal (P.slab.n p)).toReal • F p = P.slab.n p * F p := by
    filter_upwards [ae_restrict_mem R.strip_measurable] with p hp
    rw [ENNReal.toReal_ofReal (P.slab.positive p.1 (R.interval_subset hp.1) p.2).le,smul_eq_mul]
  have hi : IntegrableOn (fun p => P.slab.n p * F p) R.strip P.joint := by
    rw [IntegrableOn,dV,restrict_withDensity R.strip_measurable,
      integrable_withDensity_iff_integrable_smul₀' hm ht] at hF
    exact hF.congr hn
  have hr : (volume.restrict (Icc 0 P.S)).restrict (Icc R.r R.s) =
      volume.restrict (Icc R.r R.s) := by
    rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr R.interval_subset]
  rw [dV,setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm ht _ R.strip_measurable,
    integral_congr_ae hn,← integral_Icc_eq_integral_Ioo,← hr]
  refine (Measure.setIntegral_compProd measurableSet_Icc .univ hi).trans ?_
  simp only [Measure.restrict_univ]
  rfl

section Current

variable {Y : ℝ × M → ℝ × E}

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- The time component of a smooth current is continuous on `[r,s] × Σ`. -/
theorem time_continuousOn (hY : SmoothVector (Time.Domain.closedInterval R.lt) Y) :
    ContinuousOn (fun p => (Y p).1) R.strip := smooth_continuousOn hY.time

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
theorem divergence_continuousOn (hY : SmoothVector (Time.Domain.closedInterval R.lt) Y) :
    ContinuousOn (R.slab.currentDivergence Y) R.strip :=
  smooth_continuousOn (R.slab.smooth_divergence hY)

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
theorem slice_continuous {F : ℝ × M → ℝ} (hF : ContinuousOn F R.strip) {t : ℝ}
    (ht : t ∈ Icc R.r R.s) : Continuous fun x => F (t,x) := continuousOn_univ.mp
  (hF.comp (Continuous.prodMk_right t).continuousOn fun x _ => ⟨ht,mem_univ x⟩)

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
theorem lapse_slice {t : ℝ} (ht : t ∈ Icc R.r R.s) : Continuous fun x => P.slab.n (t,x) :=
  R.slice_continuous (P.lapse_continuousOn.mono (prod_mono_left R.interval_subset)) ht

variable {χ : OpenPartialHomeomorph M E} {C : Set M}

/-- The divergence theorem for a current which is supported in a chart of Σ. -/
theorem chart_current (hY : SmoothVector (Time.Domain.closedInterval R.lt) Y)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hC : IsCompact C) (hs : C ⊆ χ.source)
    (h₀ : ∀ t ∈ Icc R.r R.s, ∀ x ∉ C, Y (t,x) = 0) :
    ∫ p in R.strip, R.slab.currentDivergence Y p ∂P.dV =
      (∫ x, P.slab.n (R.s,x) * (Y (R.s,x)).1 ∂sliceVolume P.slab R.s) -
        ∫ x, P.slab.n (R.r,x) * (Y (R.r,x)).1 ∂sliceVolume P.slab R.r := by
  let b : OrthonormalBasis (Fin 3) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr P.slab.dimension)
  let ρ : ℝ × E → ℝ := R.slab.density b.toBasis χ
  let Z : ℝ × E → ℝ × E := fun z => ρ z • rep χ Y z
  let W : ℝ × E → ℝ × E := (univ ×ˢ χ.target).indicator Z
  have hO : IsOpen ((univ : Set ℝ) ×ˢ χ.target) := isOpen_univ.prod χ.open_target
  have hK : IsCompact (χ '' C) := hC.image_of_continuousOn (χ.continuousOn.mono hs)
  have hKt : χ '' C ⊆ χ.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact χ.map_source (hs hx)
  have hN : IsOpen ((univ : Set ℝ) ×ˢ (χ '' C)ᶜ) := isOpen_univ.prod hK.isClosed.isOpen_compl
  have hW₀ (t) (ht : t ∈ Icc R.r R.s) (y) (hy : y ∉ χ '' C) : W (t,y) = 0 := by
    by_cases h : y ∈ χ.target
    · have h₁ : χ.symm y ∉ C := fun hx => hy ⟨_,hx,χ.right_inv h⟩
      refine (indicator_of_mem (show (t,y) ∈ univ ×ˢ χ.target from ⟨mem_univ _,h⟩) Z).trans ?_
      change ρ (t,y) • frame χ (t,χ.symm y) (Y (t,χ.symm y)) = 0
      rw [h₀ t ht _ h₁,map_zero,smul_zero]
    · exact indicator_of_notMem (fun h' => h h'.2) Z
  have hW : ContDiffOn ℝ 1 W (Icc R.r R.s ×ˢ univ) := fun z hz => by
    by_cases h : z.2 ∈ χ.target
    · have h₁ : ContDiffWithinAt ℝ ∞ Z (region (Time.Domain.closedInterval R.lt) χ) z :=
        ((R.slab.smooth_density b.toBasis hχ).smul (hY χ hχ)) z ⟨⟨hz.1,mem_univ _⟩,mem_univ _,h⟩
      have h₂ := hO.mem_nhds (show z ∈ univ ×ˢ χ.target from ⟨mem_univ _,h⟩)
      refine ((h₁.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ h₂)).of_le
        (by simp)).congr_of_eventuallyEq ?_ (indicator_of_mem
          (show z ∈ univ ×ˢ χ.target from ⟨mem_univ _,h⟩) Z)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h₂] with w hw using indicator_of_mem hw Z
    · have h₁ : z.2 ∉ χ '' C := fun h' => h (hKt h')
      refine contDiffWithinAt_const (c := 0) |>.congr_of_eventuallyEq ?_ (hW₀ z.1 hz.1 z.2 h₁)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (hN.mem_nhds ⟨mem_univ _,h₁⟩)] with w hw hw'
      exact hW₀ w.1 hw.1 w.2 hw'.2
  have hρ {t : ℝ} (ht : t ∈ Icc R.r R.s) {y : E} (hy : y ∈ χ.target) : ρ (t,y) =
      P.slab.n (t,χ.symm y) * metricDensity b (P.slab.spatialIn χ (t,y)) :=
    R.slab.spacetime_density b.toBasis ⟨ht,hy⟩
  have hi {t : ℝ} (ht : t ∈ Icc R.r R.s) {F : M → ℝ} (hF : Continuous F)
      (hF₀ : ∀ x ∉ C, F x = 0) : ∫ x, P.slab.n (t,x) * F x ∂sliceVolume P.slab t =
        ∫ y, χ.target.indicator (fun y => ρ (t,y) * F (χ.symm y)) y := by
    have h₁ : Integrable (fun x => P.slab.n (t,x) * F x) (sliceVolume P.slab t) :=
      integrable_slice ((R.lapse_slice ht).mul hF) hC
        (fun x hx => (congrArg (P.slab.n (t,x) * ·) (hF₀ x hx)).trans (mul_zero _)) t
    have h₂ : Function.support (fun x => P.slab.n (t,x) * F x) ⊆ χ.source := fun x hx =>
      hs (by_contra fun h => hx (by simp only [hF₀ x h,mul_zero]))
    have ht' := R.interval_subset ht
    rw [sliceVolume_eq P.slab b ht'] at h₁ ⊢
    rw [← ((P.slab.riemannian t ht').toSmoothMetric.integral_chart b hχ h₁ h₂).2,
      integral_indicator χ.open_target.measurableSet]
    refine setIntegral_congr_fun χ.open_target.measurableSet fun y hy => ?_
    exact (mul_right_comm _ _ _).trans (congrArg (· * F (χ.symm y)) (hρ ht hy).symm)
  have hcap {t : ℝ} (ht : t ∈ Icc R.r R.s) : ∫ y, (W (t,y)).1 =
      ∫ x, P.slab.n (t,x) * (Y (t,x)).1 ∂sliceVolume P.slab t := by
    rw [hi ht (R.slice_continuous (R.time_continuousOn hY) ht) fun x hx => by
      rw [h₀ t ht x hx]; rfl]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases h : y ∈ χ.target
    · dsimp only [W]
      rw [indicator_of_mem h,indicator_of_mem (show (t,y) ∈ univ ×ˢ χ.target from ⟨mem_univ _,h⟩)]
      rfl
    · dsimp only [W]
      rw [indicator_of_notMem h,indicator_of_notMem fun h' : (t,y) ∈ univ ×ˢ χ.target => h h'.2]
      rfl
  have hD₀ (t) (ht : t ∈ Icc R.r R.s) (x) (hx : x ∉ C) :
      R.slab.currentDivergence Y (t,x) = 0 :=
    R.slab.divergence_zero (isOpen_univ.prod hC.isClosed.isOpen_compl) ⟨mem_univ _,hx⟩
      (fun q hq hq' => h₀ q.1 hq' q.2 hq.2) ht
  have hF : IntegrableOn (R.slab.currentDivergence Y) R.strip P.dV :=
    R.integrable_strip (R.divergence_continuousOn hY) (isCompact_Icc.prod hC)
      fun p hp h => hD₀ p.1 hp.1 p.2 fun hx => h ⟨hp.1,hx⟩
  rw [R.integral_strip hF,← hcap (right_mem_Icc.mpr R.lt.le),← hcap (left_mem_Icc.mpr R.lt.le),
    ← Regions.interval_trace R.lt hW hK hW₀]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht' := Ioo_subset_Icc_self ht
  rw [hi ht' (R.slice_continuous (R.divergence_continuousOn hY) ht') (hD₀ t ht')]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change _ = traceL (fderiv ℝ W (t,y))
  by_cases h : y ∈ χ.target
  · have h₁ : W =ᶠ[𝓝 (t,y)] Z := by
      filter_upwards [hO.mem_nhds ⟨mem_univ _,h⟩] with w hw using indicator_of_mem hw Z
    rw [indicator_of_mem h,h₁.fderiv_eq]
    exact R.slab.divergence_density b.toBasis hY hχ (z := (t,y))
      (show t ∈ interior (Icc R.r R.s) by rwa [interior_Icc]) h
  · have h₁ : W =ᶠ[𝓝 (t,y)] fun _ => 0 := by
      filter_upwards [hN.mem_nhds ⟨mem_univ _,fun h' => h (hKt h')⟩,
        prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem] with w hw hw'
      exact hW₀ w.1 hw'.1 w.2 hw.2
    rw [indicator_of_notMem h,h₁.fderiv_eq,fderiv_fun_const,Pi.zero_apply,map_zero]

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smooth_of_space {J : Time.Domain} {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ψ) :
    SmoothFunction J E fun p : ℝ × M => ψ p.2 := fun χ hχ => by
  have h : ContDiffOn ℝ ∞ (ψ ∘ χ.symm) χ.target :=
    (hψ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ)).contDiffOn
  exact h.comp contDiff_snd.contDiffOn fun z hz => hz.2.2

/-- **The divergence theorem on the whole region.** -/
theorem whole_current (hY : SmoothVector (Time.Domain.closedInterval R.lt) Y) {K : Set (ℝ × M)}
    (hK : IsCompact K) (h₀ : ∀ p ∈ R.strip, p ∉ K → Y p = 0) :
    ∫ p in R.strip, R.slab.currentDivergence Y p ∂P.dV =
      (∫ x, P.slab.n (R.s,x) * (Y (R.s,x)).1 ∂sliceVolume P.slab R.s) -
        ∫ x, P.slab.n (R.r,x) * (Y (R.r,x)).1 ∂sliceVolume P.slab R.r := by
  have hC : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  obtain ⟨N,ψ,-,hψ,W,-,hW,h₁⟩ := Coarea.compact_localization 𝓘(ℝ,E) hC (𝓥 := {univ})
    (fun V hV => (mem_singleton_iff.mp hV) ▸ isOpen_univ) (by simp)
  choose hk e he V hV hs hs' using hψ
  let Z (i : Fin N) (p : ℝ × M) : ℝ × E := ψ i p.2 • Y p
  have hZ (i : Fin N) : SmoothVector (Time.Domain.closedInterval R.lt) (Z i) :=
    SmoothVector.smul (smooth_of_space (ψ i).contMDiff) hY
  have hZ₀ (i : Fin N) (t) (_ : t ∈ Icc R.r R.s) (x) (hx : x ∉ tsupport (ψ i)) : Z i (t,x) = 0 := by
    change ψ i x • Y (t,x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  have hsum (p) (hp : p ∈ R.strip) : Y p = ∑ i, Z i p := by
    simp only [Z]
    rw [← Finset.sum_smul]
    by_cases h : p ∈ K
    · rw [h₁ p.2 (hW ⟨p,h,rfl⟩),one_smul]
    · rw [h₀ p hp h,smul_zero]
  have hi (i : Fin N) : IntegrableOn (R.slab.currentDivergence (Z i)) R.strip P.dV := by
    refine R.integrable_strip (K := Icc R.r R.s ×ˢ tsupport (ψ i))
      (R.divergence_continuousOn (hZ i)) (isCompact_Icc.prod (hk i).isCompact) fun p hp h => ?_
    have h₂ : p.2 ∉ tsupport (ψ i) := fun hx => h ⟨hp.1,hx⟩
    exact R.slab.divergence_zero (isOpen_univ.prod (isClosed_tsupport (ψ i)).isOpen_compl)
      ⟨mem_univ _,h₂⟩ (fun q hq hq' => hZ₀ i q.1 hq' q.2 hq.2) hp.1
  have hcap {t : ℝ} (ht : t ∈ Icc R.r R.s) : ∫ x, P.slab.n (t,x) * (Y (t,x)).1
      ∂sliceVolume P.slab t = ∑ i, ∫ x, P.slab.n (t,x) * (Z i (t,x)).1 ∂sliceVolume P.slab t := by
    have h₂ (i : Fin N) : Integrable (fun x => P.slab.n (t,x) * (Z i (t,x)).1)
        (sliceVolume P.slab t) := integrable_slice ((R.lapse_slice ht).mul
      (R.slice_continuous (R.time_continuousOn (hZ i)) ht)) (hk i).isCompact (fun x hx =>
        (congrArg (fun v : ℝ × E => P.slab.n (t,x) * v.1) (hZ₀ i t ht x hx)).trans (mul_zero _)) t
    rw [← integral_finsetSum _ fun i _ => h₂ i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [hsum _ ⟨ht,mem_univ _⟩,Prod.fst_sum,Finset.mul_sum]
  have hd : ∫ p in R.strip, R.slab.currentDivergence Y p ∂P.dV =
      ∑ i, ∫ p in R.strip, R.slab.currentDivergence (Z i) p ∂P.dV := by
    rw [← integral_finsetSum _ fun i _ => hi i]
    refine setIntegral_congr_fun R.strip_measurable fun p hp => ?_
    exact (R.slab.divergence_congr (fun q hq => hsum q ⟨hq,mem_univ _⟩) hp.1).trans
      (R.slab.divergence_sum _ hZ hp.1)
  rw [hd,hcap (right_mem_Icc.mpr R.lt.le),hcap (left_mem_Icc.mpr R.lt.le),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    R.chart_current (hZ i) (he i) (hk i).isCompact (hs i) (hZ₀ i)

end Current

end Region

end Curvature.ProductSlab.NormalProduct
