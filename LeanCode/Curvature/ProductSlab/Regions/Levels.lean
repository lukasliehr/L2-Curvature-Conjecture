import Curvature.ProductSlab.Regions.Density
import Curvature.ProductSlab.Regions.Whole
import Mathlib.Topology.PartitionOfUnity

/-!
# Fluxes through the levels of an optical function

For `st:improve1:fixed:regions`. The coarea formula writes `dV` as `|∇w|⁻¹ dμ_{w=z} dz`. The flux of
a continuous function with compact support through `{w = z}` is continuous in z, by a partition of
unity and the coordinates `(t,z,y)`.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab.NormalProduct

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (lapseExt lapseExt_measurable space)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {P : NormalProduct E M}

namespace OpticalFunction

variable {Q : P.OpticalFunction} {r s : ℝ}

namespace LevelChart

variable (X : Q.LevelChart)

/-- The coordinates `(t,z,y)` of a point. -/
def coordinates (p : ℝ × M) : ℝ × ℝ × R₂ := (p.1,X.split (X.chart p.1 p.2))

theorem coordinates_continuousOn : ContinuousOn X.coordinates (P.carrier ∩ X.source) :=
  continuous_fst.continuousOn.prodMk
    (X.split.continuous.comp_continuousOn X.smooth.continuousOn)

variable {X} in
theorem coordinates_point {q : ℝ × ℝ × R₂} (hq : q ∈ X.range) : X.coordinates (X.point q) = q := by
  refine Prod.ext rfl ?_
  change X.split (X.chart q.1 ((X.chart q.1).symm (X.split.symm q.2))) = _
  rw [(X.chart q.1).right_inv ((X.mem_target q.1 hq.1.1 q.2).mp hq.2),X.split.apply_symm_apply]

variable {X} in
theorem coordinates_mem {p : ℝ × M} (hp : p ∈ P.carrier ∩ X.source) :
    X.coordinates p ∈ X.range := by
  refine ⟨⟨hp.1.1,mem_univ _⟩,(X.mem_target p.1 hp.1.1 _).mpr ?_⟩
  rw [X.split.symm_apply_apply]
  exact (X.chart p.1).map_source ((X.mem_source p.1 hp.1.1 p.2).mp hp.2)

end LevelChart

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → ℝ} {K : Set (ℝ × M)}

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [BorelSpace M] in
/-- A function which is continuous on `[r,s] × Σ` and zero elsewhere, is a Borel function. -/
theorem measurable_of_strip [OpensMeasurableSpace (ℝ × M)]
    (hK : K ⊆ Icc r s ×ˢ univ) (hF : ContinuousOn F (Icc r s ×ˢ univ))
    (h₀ : ∀ p ∉ K, F p = 0) : Measurable F := by
  classical
  have h : F = (Icc r s ×ˢ univ).indicator F := (indicator_eq_self.mpr fun p hp =>
    hK (by_contra fun h => hp (h₀ p h))).symm
  rw [h,← piecewise_eq_indicator]
  exact hF.measurable_piecewise continuousOn_const (isClosed_Icc.prod isClosed_univ).measurableSet

/-- The flux through the levels is continuous for a function supported in a level chart. -/
theorem LevelChart.flux_continuous (X : Q.LevelChart) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ P.S)
    (hK : IsCompact K) (hKs : K ⊆ Icc r s ×ˢ univ ∩ X.source)
    (hF : ContinuousOn F (Icc r s ×ˢ univ)) (h₀ : ∀ p ∉ K, F p = 0) (h₁ : ∀ p, 0 ≤ F p) :
    Continuous fun z => ∫ p, F p ∂Q.faceMeasure z r s := by
  have hI : Icc r s ⊆ Icc 0 P.S := Icc_subset_Icc hr hs
  let I : Set (ℝ × ℝ × R₂) := Icc r s ×ˢ univ
  let Ψ : ℝ × ℝ × R₂ → ℝ := X.range.indicator fun q => F (X.point q) * X.density q
  let L := X.coordinates '' K
  have hKc : K ⊆ P.carrier ∩ X.source := fun p hp => ⟨⟨hI (hKs hp).1.1,mem_univ _⟩,(hKs hp).2⟩
  have hL : IsCompact L := hK.image_of_continuousOn (X.coordinates_continuousOn.mono hKc)
  have hLr : L ⊆ X.range := by
    rintro _ ⟨p,hp,rfl⟩
    exact coordinates_mem (hKc hp)
  have hΨ₀ (q) (hq : q ∉ L) : Ψ q = 0 := by
    by_cases h : q ∈ X.range
    · refine (indicator_of_mem h _).trans ?_
      rw [h₀ _ fun h' => hq ⟨_,h',coordinates_point h⟩,zero_mul]
    · exact indicator_of_notMem h _
  have hΨ : ContinuousOn Ψ I := fun q hq => by
    by_cases h : q ∈ X.target
    · have hm : I ∩ X.target ⊆ X.range := fun q hq => ⟨⟨hI hq.1.1,mem_univ _⟩,hq.2⟩
      have h₂ : ContinuousOn (fun q => F (X.point q) * X.density q) (I ∩ X.target) :=
        (hF.comp (X.point_continuousOn.mono hm) fun q hq => ⟨hq.1.1,mem_univ _⟩).mul
          (X.density_continuousOn.mono hm)
      exact ((h₂ q ⟨hq,h⟩).congr (fun q hq => indicator_of_mem (hm hq) _)
        (indicator_of_mem (hm ⟨hq,h⟩) _)).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (X.target_open.mem_nhds h))
    · have h₂ : q ∉ L := fun h' => h (hLr h').2
      refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq ?_ (hΨ₀ q h₂)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hL.isClosed.isOpen_compl.mem_nhds h₂)] with q hq
        using hΨ₀ q hq
  have hU : MeasurableSet (Ioo r s ×ˢ (univ : Set R₂)) := measurableSet_Ioo.prod .univ
  have hm (z : ℝ) : ∫ p, F p ∂Q.faceMeasure z r s =
      ∫ a in Ioo r s ×ˢ univ, Ψ (a.1,z,a.2) := by
    have hFm := measurable_of_strip (hKs.trans inter_subset_left) hF h₀
    have hι : Continuous fun a : ℝ × R₂ => (a.1,z,a.2) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have h₂ : ContinuousOn (fun a : ℝ × R₂ => Ψ (a.1,z,a.2)) (Ioo r s ×ˢ univ) :=
      hΨ.comp hι.continuousOn fun a ha => ⟨Ioo_subset_Icc_self ha.1,mem_univ _⟩
    have h₃ (q) : 0 ≤ Ψ q := indicator_nonneg (fun q hq => mul_nonneg (h₁ _)
      (mul_nonneg (P.slab.positive q.1 hq.1.1 _).le (Real.sqrt_nonneg _))) q
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h₁) hFm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => h₃ _) (h₂.aestronglyMeasurable hU),
      X.lintegral_faceMeasure hr hs hFm.ennreal_ofReal fun p hp => (hKs (by_contra fun h =>
        hp (by simp only [h₀ p h,ENNReal.ofReal_zero]))).2]
    have hA : MeasurableSet (X.parameters z r s) :=
      (measurableSet_Ioo.preimage measurable_fst).inter (X.target_open.preimage hι).measurableSet
    rw [← lintegral_indicator hA,← lintegral_indicator hU]
    refine congrArg ENNReal.toReal (lintegral_congr fun a => ?_)
    by_cases ha : a ∈ X.parameters z r s
    · have ha' : (a.1,z,a.2) ∈ X.range := ⟨⟨hI (Ioo_subset_Icc_self ha.1),mem_univ _⟩,ha.2⟩
      rw [indicator_of_mem ha,indicator_of_mem (show a ∈ Ioo r s ×ˢ univ from ⟨ha.1,mem_univ _⟩),
        show Ψ (a.1,z,a.2) = _ from indicator_of_mem ha' _,ENNReal.ofReal_mul (h₁ _)]
    · rw [indicator_of_notMem ha]
      by_cases h : a ∈ Ioo r s ×ˢ (univ : Set R₂)
      · rw [indicator_of_mem h,show Ψ (a.1,z,a.2) = 0 from
          indicator_of_notMem (fun h' => ha ⟨h.1,h'.2⟩) _,ENNReal.ofReal_zero]
      · rw [indicator_of_notMem h]
  let C : Set R₂ := (fun q : ℝ × ℝ × R₂ => q.2.2) '' L
  have hC : IsCompact C := hL.image (continuous_snd.comp continuous_snd)
  let f (z : ℝ) (a : ℝ × R₂) : ℝ := Ψ (projIcc r s hrs a.1,z,a.2)
  have hf : Continuous f.uncurry := hΨ.comp_continuous
    (f := fun x : ℝ × ℝ × R₂ => ((projIcc r s hrs x.2.1 : ℝ),x.1,x.2.2))
    ((continuous_subtype_val.comp (continuous_projIcc.comp
      (continuous_fst.comp continuous_snd))).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    fun x => ⟨(projIcc r s hrs x.2.1).2,mem_univ _⟩
  refine (continuous_parametric_integral_of_continuous (μ := volume) hf
    ((isCompact_Icc (a := r) (b := s)).prod hC)).congr fun z => ?_
  rw [hm z]
  calc ∫ a in Icc r s ×ˢ C, f z a = ∫ a in Icc r s ×ˢ C, Ψ (a.1,z,a.2) :=
        setIntegral_congr_fun (isCompact_Icc.prod hC).measurableSet fun a ha => by
          simp only [f,projIcc_of_mem hrs ha.1]
    _ = ∫ a in Icc r s ×ˢ univ, Ψ (a.1,z,a.2) :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Icc r s ×ˢ C)
          (measurableSet_Icc.prod .univ) (prod_mono_right (subset_univ C)) fun a ha =>
            hΨ₀ _ fun h => ha.2 ⟨ha.1.1,mem_image_of_mem _ h⟩).symm
    _ = ∫ a in Ioo r s ×ˢ univ, Ψ (a.1,z,a.2) :=
        setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm .rfl)

/-- A continuous function with compact support is integrable on every level. -/
theorem integrable_flux (hr : 0 ≤ r) (hs : s ≤ P.S) (hK : IsCompact K)
    (hKs : K ⊆ Icc r s ×ˢ univ) (hF : ContinuousOn F (Icc r s ×ˢ univ))
    (h₀ : ∀ p ∉ K, F p = 0) (z : ℝ) : Integrable F (Q.faceMeasure z r s) := by
  have := Q.faceMeasure_locallyFinite (c := z) hr hs
  exact (integrableOn_iff_integrable_of_support_subset fun p hp =>
    by_contra fun h => hp (h₀ p h)).mp ((hF.mono hKs).integrableOn_compact hK)

/-- The flux of a nonnegative function with compact support is continuous in the level. -/
theorem flux_continuous (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ P.S) (hK : IsCompact K)
    (hKs : K ⊆ Icc r s ×ˢ univ) (hF : ContinuousOn F (Icc r s ×ˢ univ))
    (h₀ : ∀ p ∉ K, F p = 0) (h₁ : ∀ p, 0 ≤ F p) :
    Continuous fun z => ∫ p, F p ∂Q.faceMeasure z r s := by
  have hc : K ⊆ P.carrier := hKs.trans (prod_mono_left (Icc_subset_Icc hr hs))
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,E)
  choose X hX using fun p : K => Q.exists_levelChart (hc p.2)
  obtain ⟨t,ht⟩ := hK.elim_nhds_subcover' (fun p hp => (X ⟨p,hp⟩).source)
    fun p hp => (X ⟨p,hp⟩).source_open.mem_nhds (hX ⟨p,hp⟩)
  let e := t.equivFin
  obtain ⟨f,hf,hsum,hf₁,-⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i => (X (e.symm i)).source) (fun i => (X _).source_open) hK fun p hp => by
      obtain ⟨q,hq,hp'⟩ := mem_iUnion₂.mp (ht hp)
      exact mem_iUnion.mpr ⟨e ⟨q,hq⟩,by simpa only [Equiv.symm_apply_apply] using hp'⟩
  have hi (i) : ContinuousOn (fun p => f i p * F p) (Icc r s ×ˢ univ) :=
    (f i).continuous.continuousOn.mul hF
  have hj (i) (z : ℝ) : Integrable (fun p => f i p * F p) (Q.faceMeasure z r s) :=
    integrable_flux hr hs hK hKs (hi i) (fun p hp => by rw [h₀ p hp,mul_zero]) z
  have h₂ : (fun z => ∫ p, F p ∂Q.faceMeasure z r s) =
      fun z => ∑ i, ∫ p, f i p * F p ∂Q.faceMeasure z r s := funext fun z => by
    rw [← integral_finsetSum _ fun i _ => hj i z]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases hp : p ∈ K
    · have h₃ : ∑ i, f i p = 1 := by simpa only [Finset.sum_apply,Pi.one_apply] using hsum hp
      exact (one_mul _).symm.trans ((congrArg (· * F p) h₃.symm).trans (Finset.sum_mul _ _ _))
    · simp only [h₀ p hp,mul_zero,Finset.sum_const_zero]
  rw [h₂]
  refine continuous_finsetSum _ fun i _ => (X (e.symm i)).flux_continuous hr hrs hs
    (hK.inter_left (isClosed_tsupport (f i))) (fun p hp => ⟨hKs hp.2,hf i hp.1⟩) (hi i)
      (fun p hp => ?_) fun p => mul_nonneg (hf₁ i p).1 (h₁ p)
  by_cases h : p ∈ K
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hp ⟨h',h⟩,zero_mul]
  · rw [h₀ p h,mul_zero]

variable (Q) in
/-- The coarea formula `dV = |∇w|⁻¹ dμ_{w=z} dz` for the face measures. -/
theorem coarea_faceMeasure (hr : 0 ≤ r) (hs : s ≤ P.S) {f : ℝ × M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in Icc r s ×ˢ univ, f p ∂P.dV =
      ∫⁻ z, ∫⁻ p, f p * ENNReal.ofReal (TransportCap.lapse P.slab Q.w p) ∂Q.faceMeasure z r s := by
  let U : Set (ℝ × M) := Ioo r s ×ˢ univ
  have hU : MeasurableSet U := measurableSet_Ioo.prod .univ
  have hUs : U ⊆ space (Time.Domain.closedInterval P.pos) M :=
    prod_mono_left (Ioo_subset_Icc_self.trans (Icc_subset_Icc hr hs))
  let bE (p : ℝ × M) : ℝ≥0∞ := ENNReal.ofReal
    ((space (Time.Domain.closedInterval P.pos) M).indicator (TransportCap.lapse P.slab Q.w) p)
  have hb : Measurable bE := (TransportCap.lapse_measurable Q.regular).ennreal_ofReal
  have hb' {p : ℝ × M} (hp : p ∈ U) : bE p = ENNReal.ofReal (TransportCap.lapse P.slab Q.w p) :=
    congrArg ENNReal.ofReal (indicator_of_mem (hUs hp) _)
  have h₁ : (Icc r s ×ˢ (univ : Set M) : Set (ℝ × M)) =ᵐ[P.dV] U := by
    have h₂ : P.dV ({r,s} ×ˢ univ) = 0 :=
      P.dV_null (toFinite _).measurableSet ((toFinite _).measure_zero _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₂] with p hp
    refine propext ⟨fun h => ⟨⟨h.1.1.lt_of_ne fun h' => hp ⟨.inl h'.symm,mem_univ _⟩,
      h.1.2.lt_of_ne fun h' => hp ⟨.inr h',mem_univ _⟩⟩,mem_univ _⟩,
      fun h => ⟨Ioo_subset_Icc_self h.1,mem_univ _⟩⟩
  rw [setLIntegral_congr h₁,← lintegral_indicator hU]
  refine (TransportCap.coarea_face Q.regular (hf.indicator hU)).trans
    (lintegral_congr fun z => ?_)
  have h₃ : ∫⁻ p, f p * ENNReal.ofReal (TransportCap.lapse P.slab Q.w p) ∂Q.faceMeasure z r s =
      ∫⁻ p, U.indicator (fun p => f p * bE p) p
        ∂(TransportCap.face P.slab Q.w z).withDensity (lapseExt P.slab) := by
    rw [lintegral_indicator hU]
    exact setLIntegral_congr_fun hU fun p hp => by rw [hb' hp]
  have hg : Measurable (U.indicator fun p => f p * bE p) := (hf.mul hb).indicator hU
  rw [h₃,lintegral_withDensity_eq_lintegral_mul _ (lapseExt_measurable _) hg]
  refine lintegral_congr fun p => ?_
  rw [Pi.mul_apply]
  by_cases h : p ∈ U
  · rw [indicator_of_mem h,indicator_of_mem h,hb' h,lapseExt,indicator_of_mem (hUs h),
      ENNReal.ofReal_mul (P.slab.positive _ (hUs h).1 _).le]
    ring
  · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul,mul_zero]

variable (Q) in
/-- The face measure is carried by the level. -/
theorem faceMeasure_ae (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ P.S) (z : ℝ) :
    ∀ᵐ p ∂Q.faceMeasure z r s, p.1 ∈ Ioo r s ∧ Q.w p = z := by
  filter_upwards [(Q.region z hr hrs hs).faceMeasure_carrier] with p hp using ⟨hp.2,hp.1.2⟩

end OpticalFunction

end Curvature.ProductSlab.NormalProduct
