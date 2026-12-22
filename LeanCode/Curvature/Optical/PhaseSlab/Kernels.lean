import Curvature.Optical.PhaseSlab.Measures

/-!
# Joint measurability of the section areas

For `st:fm136-1:optical-slab`. The slice volumes form an s-finite kernel in the time and the section
areas form an s-finite kernel in the time, the level and the angle. For the sections one writes the
area with the coarea factor as the limit of the volumes between two levels.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem lift_support {χ : OpenPartialHomeomorph M E} (φ : E → ℝ) :
    Function.support (lift χ φ) ⊆ χ.source := fun _ hx => by
  by_contra h
  exact hx (lift_of_notMem h φ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E]
  [BorelSpace M] [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A bump has a finite integral for every measure which is finite on compact sets. -/
theorem lift_finite {χ : OpenPartialHomeomorph M E} {φ : E → ℝ} (hφ : Bump χ.target φ)
    {μ : Measure M} (hμ : ∀ K, IsCompact K → μ K < ⊤) : ∫⁻ x, lift χ φ x ∂μ < ⊤ := by
  obtain ⟨C,hC⟩ := hφ.compact.exists_bound_of_continuous hφ.continuous
  let K : Set M := χ.symm '' tsupport φ
  have hK : IsCompact K :=
    hφ.compact.isCompact.image_of_continuousOn (χ.continuousOn_symm.mono hφ.support)
  have hle (x : M) : lift χ φ x ≤ K.indicator (fun _ => ENNReal.ofReal C) x := by
    by_cases hx : x ∈ χ.source
    · by_cases h0 : φ (χ x) = 0
      · rw [lift_of_mem hx,h0,ENNReal.ofReal_zero]
        exact zero_le
      · rw [lift_of_mem hx,
          indicator_of_mem (show x ∈ K from ⟨χ x,subset_tsupport _ h0,χ.left_inv hx⟩)]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC _))
    · rw [lift_of_notMem hx]
      exact zero_le
  exact ((lintegral_mono hle).trans (lintegral_indicator_const_le _ _)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ K hK))

/-- The parametric integral of an indicator is measurable. -/
theorem measurable_section {Z : Type*} [MeasurableSpace Z] {S : Set (Z × E)}
    {H : Z × E → ℝ≥0∞} {F : Z → ℝ≥0∞} (hH : Measurable (S.indicator H))
    (hF : ∀ z, F z = ∫⁻ y, S.indicator H (z,y)) : Measurable F := by
  rw [funext hF]
  exact hH.lintegral_prod_right'

/-- A function which is continuous on a Borel set is measurable after extension by zero. -/
theorem measurable_extension {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {S : Set Z} {H : Z → ℝ≥0∞} (hS : MeasurableSet S)
    (hH : ContinuousOn H S) : Measurable (S.indicator H) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hH.measurable_piecewise continuousOn_const hS

section Slice

variable (D : NormalSlab J E M) {t : ℝ} {χ : OpenPartialHomeomorph M E} {φ : E → ℝ}

theorem carrier_measurable (J : Time.Domain) : MeasurableSet J.carrier :=
  J.connected.measurableSet

/-- The integrand of a bump in a chart. -/
def slab (χ : OpenPartialHomeomorph M E) (φ : E → ℝ) (z : ℝ × E) : ℝ≥0∞ :=
  ENNReal.ofReal (φ z.2) * ENNReal.ofReal (density D χ z)

/-- The slice integral of a part of a bump in a chart. -/
theorem slice_part (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (ht : t ∈ J.carrier) (hφ : Continuous φ)
    {B : Set M} (hB : MeasurableSet B) :
    ∫⁻ x, B.indicator (lift χ φ) x ∂sliceVolume D t =
      ∫⁻ y, (χ.target ∩ χ.symm ⁻¹' B).indicator (fun y => slab D χ φ (t,y)) y := by
  have hs : Function.support (B.indicator (lift χ φ)) ⊆ χ.source := by
    rw [support_indicator]
    exact inter_subset_right.trans (lift_support φ)
  rw [lintegral_sliceVolume D hχ ht ((measurable_lift χ hφ).indicator hB) hs,
    ← lintegral_indicator χ.open_target.measurableSet]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ χ.target
  · rw [indicator_of_mem hy]
    by_cases hb : χ.symm y ∈ B
    · rw [indicator_of_mem hb,indicator_of_mem (show y ∈ χ.target ∩ χ.symm ⁻¹' B from ⟨hy,hb⟩),
        lift_of_mem (χ.map_target hy),χ.right_inv hy]
      rfl
    · rw [indicator_of_notMem hb,indicator_of_notMem fun h => hb h.2,zero_mul]
  · rw [indicator_of_notMem hy,indicator_of_notMem fun h => hy h.1]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace E] [BorelSpace E] in
theorem slab_continuousOn (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hφ : Continuous φ) :
    ContinuousOn (slab D χ φ) (J.carrier ×ˢ χ.target) := by
  have h : ContinuousOn (fun z : ℝ × E => φ z.2 * density D χ z) (J.carrier ×ˢ χ.target) :=
    (hφ.comp continuous_snd).continuousOn.mul (density_continuousOn D hχ)
  refine (ENNReal.continuous_ofReal.comp_continuousOn h).congr fun z _ => ?_
  exact (ENNReal.ofReal_mul' (Real.sqrt_nonneg _)).symm

theorem sliceVolume_bump (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hφ : Continuous φ) :
    Measurable fun t => ∫⁻ x, lift χ φ x ∂sliceVolume D t := by
  have hS : MeasurableSet (J.carrier ×ˢ χ.target) :=
    (carrier_measurable J).prod χ.open_target.measurableSet
  refine measurable_section (measurable_extension hS (slab_continuousOn D hχ hφ)) fun t => ?_
  by_cases ht : t ∈ J.carrier
  · have h := slice_part D hχ ht hφ MeasurableSet.univ
    simp only [indicator_univ,preimage_univ,inter_univ] at h
    rw [h]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ χ.target
    · rw [indicator_of_mem hy,indicator_of_mem (show (t,y) ∈ J.carrier ×ˢ χ.target from ⟨ht,hy⟩)]
    · rw [indicator_of_notMem hy,
        indicator_of_notMem fun h : (t,y) ∈ J.carrier ×ˢ χ.target => hy h.2]
  · rw [sliceVolume_outside D ht,lintegral_zero_measure]
    refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun y => ?_)).symm
    exact indicator_of_notMem (fun h => ht h.1) _

theorem exists_sliceKernel :
    ∃ K : Kernel ℝ M, IsSFiniteKernel K ∧ ∀ t, K t = sliceVolume D t :=
  exists_kernel (fun x _ hφ => sliceVolume_bump D (chart_mem_maximalAtlas x) hφ.continuous)
    fun _ _ hφ t => lift_finite hφ (sliceVolume_properties D t).2.1

/-- The slice volumes as a kernel of the time. -/
def sliceKernel : Kernel ℝ M :=
  ⟨sliceVolume D,by
    obtain ⟨K,-,hK⟩ := exists_sliceKernel D
    exact (funext hK : (fun t => K t) = _) ▸ K.measurable⟩

@[simp] theorem sliceKernel_apply (t : ℝ) : sliceKernel D t = sliceVolume D t := rfl

instance : IsSFiniteKernel (sliceKernel D) := by
  obtain ⟨K,h,hK⟩ := exists_sliceKernel D
  have he : sliceKernel D = K := Kernel.ext fun t => (hK t).symm
  exact he ▸ h

end Slice

section Section

variable {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {t s : ℝ} {θ : A}
    {χ : OpenPartialHomeomorph M E} {φ : E → ℝ}

open Classical in
/-- The section area with the coarea factor, `b dA_{t,s,ω}`. -/
def levelArea (t s : ℝ) (θ : A) : Measure M :=
  if h : t ∈ J.carrier ∧ θ ∈ O then (regular P h.1 h.2).slice s else 0

/-- The parameters and the coordinates of the points of the slab. -/
def params (_ : PositivePhase D G O) (χ : OpenPartialHomeomorph M E) : Set ((ℝ × ℝ × A) × E) :=
  {z | z.1.1 ∈ J.carrier ∧ z.1.2.2 ∈ O ∧ z.2 ∈ χ.target}

/-- The part between two levels in a chart. -/
def band (χ : OpenPartialHomeomorph M E) (n : ℕ) : Set ((ℝ × ℝ × A) × E) :=
  params P χ ∩ (fun z => (z.1.2.1,P.u (z.1.1,χ.symm z.2,z.1.2.2))) ⁻¹'
    {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < q.1 + 1/((n:ℝ)+1)}

theorem band_integral (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (ht : t ∈ J.carrier) (hθ : θ ∈ O)
    (hφ : Continuous φ) (n : ℕ) :
    ∫⁻ y, (band P χ n).indicator (fun z => slab D χ φ (z.1.1,z.2)) ((t,s,θ),y) =
      ∫⁻ x, ((fun x => P.u (t,x,θ)) ⁻¹' Ioo s (s + 1/((n:ℝ)+1))).indicator (lift χ φ) x
        ∂sliceVolume D t := by
  have hB : MeasurableSet ((fun x => P.u (t,x,θ)) ⁻¹' Ioo s (s + 1/((n:ℝ)+1))) :=
    (slice_smooth P hθ ht).continuous.measurable measurableSet_Ioo
  rw [slice_part D hχ ht hφ hB]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ χ.target ∩ χ.symm ⁻¹' ((fun x => P.u (t,x,θ)) ⁻¹' Ioo s (s + 1/((n:ℝ)+1)))
  · rw [indicator_of_mem hy,indicator_of_mem (show ((t,s,θ),y) ∈ band P χ n from
      ⟨⟨ht,hθ,hy.1⟩,hy.2⟩)]
  · rw [indicator_of_notMem hy,indicator_of_notMem fun h : ((t,s,θ),y) ∈ band P χ n =>
      hy ⟨h.1.2.2,h.2⟩]

variable [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ,G) ∞ A] [SecondCountableTopology A] in
theorem params_measurable : MeasurableSet (params P χ) := by
  have h1 : MeasurableSet {z : (ℝ × ℝ × A) × E | z.1.1 ∈ J.carrier} :=
    measurable_fst.fst (carrier_measurable J)
  have h2 : MeasurableSet {z : (ℝ × ℝ × A) × E | z.1.2.2 ∈ O} :=
    measurable_fst.snd.snd P.isOpen.measurableSet
  have h3 : MeasurableSet {z : (ℝ × ℝ × A) × E | z.2 ∈ χ.target} :=
    measurable_snd χ.open_target.measurableSet
  exact h1.inter (h2.inter h3)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem band_measurable (n : ℕ) : MeasurableSet (band P χ n) := by
  have hc : ContinuousOn (fun z : (ℝ × ℝ × A) × E => (z.1.2.1,P.u (z.1.1,χ.symm z.2,z.1.2.2)))
      (params P χ) := by
    refine continuous_fst.snd.fst.continuousOn.prodMk ?_
    have h1 : ContinuousOn (fun z : (ℝ × ℝ × A) × E => ((z.1.1,χ.symm z.2),z.1.2.2))
        (params P χ) := (continuous_fst.fst.continuousOn.prodMk (χ.continuousOn_symm.comp
          continuous_snd.continuousOn fun z hz => hz.2.2)).prodMk
            continuous_fst.snd.snd.continuousOn
    exact (joint_continuousOn (joint_u (P := P))).comp h1
      fun z hz => ⟨⟨hz.1,mem_univ _⟩,hz.2.1⟩
  refine measurableSet_on hc (params_measurable P) ?_
  exact ((isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))).measurableSet

theorem levelArea_bump (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hφ : Bump χ.target φ) :
    Measurable fun z : ℝ × ℝ × A => ∫⁻ x, lift χ φ x ∂levelArea P z.1 z.2.1 z.2.2 := by
  let F (n : ℕ) (z : ℝ × ℝ × A) : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞) *
    ∫⁻ y, (band P χ n).indicator (fun z => slab D χ φ (z.1.1,z.2)) (z,y)
  have hc (n : ℕ) : ContinuousOn (fun z : (ℝ × ℝ × A) × E => slab D χ φ (z.1.1,z.2))
      (band P χ n) := (slab_continuousOn D hχ hφ.continuous).comp
    (continuous_fst.fst.prodMk continuous_snd).continuousOn fun z hz => ⟨hz.1.1,hz.1.2.2⟩
  have hF (n) : Measurable (F n) := (measurable_section
    (measurable_extension (band_measurable P n) (hc n)) fun _ => rfl).const_mul _
  refine measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr ?_)
  rintro ⟨t,s,θ⟩
  by_cases h : t ∈ J.carrier ∧ θ ∈ O
  · have hl := level_limit (stdOrthonormalBasis ℝ E) (regular P h.1 h.2) hφ s
    rw [← sliceVolume_eq D _ h.1] at hl
    have he : levelArea P t s θ = (regular P h.1 h.2).slice s := dif_pos h
    simp only [he,F,band_integral P hχ h.1 h.2 hφ.continuous]
    exact hl
  · have he : levelArea P t s θ = 0 := dif_neg h
    have h0 (n y) : (band P χ n).indicator (fun z => slab D χ φ (z.1.1,z.2)) ((t,s,θ),y) = 0 :=
      indicator_of_notMem (fun hz => h ⟨hz.1.1,hz.1.2.1⟩) _
    simp only [he,F,h0,lintegral_zero,mul_zero,lintegral_zero_measure]
    exact tendsto_const_nhds

end Section

end Curvature.Optical.PhaseSlab
