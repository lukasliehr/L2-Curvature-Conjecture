import Curvature.Measure.Coarea.Boundary
import Curvature.Measure.ChartDensity
import Curvature.Measure.Divergence.Integral
import Curvature.Geometry.Current.Scalar

/-!
# The flux density of a field in one boundary chart

Step 2 of `st:coarea:slab-divergence`. In an extended chart the components
of a C¹ field, multiplied by the metric density and extended by zero, are C¹
on the whole range of the model as soon as the field has compact support in
the chart. The trace of their derivative is the density times the divergence.
-/

open Filter MeasureTheory Module Set Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Coarea

open Chart

variable {E H N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem FieldRep.move {V : ∀ p : N, TangentSpace I p} {a p q : N} {Y : E → E} {U : Set E}
    (C : FieldRep I V a p Y U) (hq : extChartAt I a q ∈ U) : FieldRep I V a q Y U :=
  ⟨C.isOpen,hq,C.regular,C.agrees⟩

variable [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E)

theorem metric_move {G : BilinearField I N} {a p q : N} {G₁ : E → Form E} {W : Set E}
    (A : MetricRepresentative I G a p G₁ W) (hs : q ∈ (extChartAt I a).source)
    (hq : extChartAt I a q ∈ W) : MetricRepresentative I G a q G₁ W :=
  ⟨hs,hq,A.metric,A.agrees⟩

/-- Metric density times the components of a field, zero off the chart. -/
def chartFlux (G : BilinearField I N) (V : ∀ p : N, TangentSpace I p) (a : N) : E → E :=
  (extChartAt I a).target.indicator fun z =>
    metricDensity b (chartMetric I G a z) • vectorEntry I a V z

theorem chartFlux_apply (G : BilinearField I N) (V : ∀ p : N, TangentSpace I p) {a p : N}
    (hp : p ∈ (extChartAt I a).source) : chartFlux b G V a (extChartAt I a p) =
      metricDensity b (chartMetric I G a (extChartAt I a p)) • chartD I a p (V p) := by
  rw [chartFlux,indicator_of_mem ((extChartAt I a).map_source hp),vectorEntry_apply hp]

variable {G : BilinearField I N} {V : ∀ p : N, TangentSpace I p} {a : N}

theorem local_flux {p : N} {Y : E → E} {U : Set E} {G₁ : E → Form E} {W : Set E}
    (C : FieldRep I V a p Y U) (A : MetricRepresentative I G a p G₁ W) :
    ContDiffOn ℝ 1 (fun z => metricDensity b (G₁ z) • Y z) (U ∩ W) ∧
    (fun z => metricDensity b (G₁ z) • Y z) =ᶠ[𝓝[range I] extChartAt I a p]
      chartFlux b G V a := by
  refine ⟨(((A.metric.density_smooth b).of_le (by simp)).mono inter_subset_right).smul
    (C.regular.mono inter_subset_left),?_⟩
  filter_upwards [extChartAt_target_mem_nhdsWithin' A.source,mem_nhdsWithin_of_mem_nhds
    ((C.isOpen.inter A.metric.isOpen).mem_nhds ⟨C.mem,A.mem⟩)] with z hz hu
  rw [chartFlux,indicator_of_mem hz,C.agrees ⟨hz,hu.1⟩,A.agrees ⟨hz,hu.2⟩]

/-- A field vanishing off a compact subset of the chart has a flux density
which vanishes off the compact image. -/
theorem chartFlux_zero {L : Set N} (h₀ : ∀ p ∉ L, V p = 0) {z : E}
    (hz : z ∉ extChartAt I a '' L) : chartFlux b G V a z = 0 := by
  by_cases ht : z ∈ (extChartAt I a).target
  · have hn : (extChartAt I a).symm z ∉ L := fun h =>
      hz ⟨_,h,(extChartAt I a).right_inv ht⟩
    rw [chartFlux,indicator_of_mem ht]
    change _ • chartD I a _ (V _) = 0
    rw [h₀ _ hn,map_zero,smul_zero]
  · exact indicator_of_notMem ht _

omit [FiniteDimensional ℝ E] in
theorem compact_image {L : Set N} (hL : IsCompact L) (hs : L ⊆ (extChartAt I a).source) :
    IsCompact (extChartAt I a '' L) :=
  hL.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)

variable [IsManifold I ∞ N] (hg : SmoothMetric I G) (hV : IsC1Field I V)

include hg hV in
theorem chartFlux_differentiable {p : N} (hp : p ∈ (extChartAt I a).source) :
    ContDiffWithinAt ℝ 1 (chartFlux b G V a) (range I) (extChartAt I a p) := by
  obtain ⟨Y,U,C⟩ := hV p a hp
  obtain ⟨G₁,W,A⟩ := hg.local_extension p a hp
  obtain ⟨h₁,h₂⟩ := local_flux b C A
  exact ((h₁.contDiffAt ((C.isOpen.inter A.metric.isOpen).mem_nhds
    ⟨C.mem,A.mem⟩)).contDiffWithinAt).congr_of_eventuallyEq h₂.symm
      (h₂.symm.self_of_nhdsWithin (extChartAt_target_subset_range _
        ((extChartAt I a).map_source hp)))

variable (hatlas : HasChartExtensions I I (id : N → N))

include hatlas hV in
/-- The trace of the derivative of the flux density. -/
theorem chartFlux_trace {p : N} (hp : p ∈ (extChartAt I a).source) :
    traceL (fderivWithin ℝ (chartFlux b G V a) (range I) (extChartAt I a p)) =
      metricDensity b (chartMetric I G a (extChartAt I a p)) * divergence hg V p := by
  obtain ⟨Y,U,C⟩ := hV p a hp
  obtain ⟨G₁,W,A⟩ := hg.local_extension p a hp
  obtain ⟨h₁,h₂⟩ := local_flux b C A
  have hr : extChartAt I a p ∈ range I := extChartAt_target_subset_range _
    ((extChartAt I a).map_source hp)
  have hd := (h₁.contDiffAt ((C.isOpen.inter A.metric.isOpen).mem_nhds
    ⟨C.mem,A.mem⟩)).differentiableAt one_ne_zero
  rw [h₂.symm.fderivWithin_eq (h₂.symm.self_of_nhdsWithin hr),
    fderivWithin_eq_fderiv (I.uniqueDiffOn _ hr) hd,boundary_divergence hg hatlas hV A C b,
    ← A.agrees ⟨(extChartAt I a).map_source hp,A.mem⟩]
  exact (mul_inv_cancel_left₀ (metricDensity_pos b (A.metric.invertible _ A.mem)).ne' _).symm

include hatlas hV b in
theorem divergence_continuous : Continuous (divergence hg V) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨Y,U,C⟩ := hV p p hp
  obtain ⟨G₁,W,A⟩ := hg.local_extension p p hp
  obtain ⟨h₁,-⟩ := local_flux b C A
  have ho := C.isOpen.inter A.metric.isOpen
  let F := fun z => (metricDensity b (G₁ z))⁻¹ *
    traceL (fderiv ℝ (fun y => metricDensity b (G₁ y) • Y y) z)
  have hF : ContinuousOn F (U ∩ W) :=
    (((A.metric.density_smooth b).continuousOn.mono inter_subset_right).inv₀
      fun z hz => (metricDensity_pos b (A.metric.invertible _ hz.2)).ne').mul
      (traceL.continuous.comp_continuousOn (h₁.continuousOn_fderiv_of_isOpen ho le_rfl))
  have hc : ContinuousAt (extChartAt I p) p := continuousAt_extChartAt p
  have hm := ho.mem_nhds ⟨C.mem,A.mem⟩
  refine ((hF.continuousAt hm).comp hc).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,hc.preimage_mem_nhds hm] with q hq hu
  exact (boundary_divergence hg hatlas hV (metric_move A hq hu.2) (C.move hu.1) b).symm

include hatlas hV b in
/-- The divergence depends only on the germ of the field. -/
theorem divergence_zero {p : N} (h₀ : ∀ᶠ q in 𝓝 p, V q = 0) : divergence hg V p = 0 := by
  have hp := mem_extChartAt_source (I := I) p
  have hr : extChartAt I p p ∈ range I := mem_range_self _
  have hc := (continuousOn_extChartAt_symm (I := I) p) _ (mem_extChartAt_target p)
  rw [ContinuousWithinAt,(extChartAt I p).left_inv hp,nhdsWithin_extChartAt_target_eq] at hc
  have he : chartFlux b G V p =ᶠ[𝓝[range I] extChartAt I p p] fun _ => 0 := by
    filter_upwards [hc.eventually h₀,extChartAt_target_mem_nhdsWithin p] with z hz ht
    rw [chartFlux,indicator_of_mem ht]
    change _ • chartD I p _ (V _) = 0
    rw [hz,map_zero,smul_zero]
  have ht := chartFlux_trace b hg hV hatlas hp
  rw [he.fderivWithin_eq (he.self_of_nhdsWithin hr)] at ht
  rw [fderivWithin_fun_const,Pi.zero_apply,map_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (metricDensity_pos b
    (chartMetric_invertible I hp (hg.nondegenerate p))).ne'

section Cutoff

variable {φ : N → ℝ} (hφ : ContMDiff I 𝓘(ℝ,ℝ) 1 φ)

include hφ hV in
omit [FiniteDimensional ℝ E] in
/-- The derivative of a C¹ function along a C¹ field is continuous. -/
theorem field_derivative_continuous : Continuous fun p => mvfderiv I φ p (V p) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨Y,U,C⟩ := hV p p hp
  let χ := extChartAt I p
  let D := fderivWithin ℝ (φ ∘ χ.symm) χ.target
  have hc : ContDiffOn ℝ 1 (φ ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.mp (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
  have hD : ContinuousOn D χ.target :=
    hc.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target _) le_rfl
  have hF : ContinuousOn (fun z => D z (Y z)) (χ.target ∩ U) :=
    (hD.mono inter_subset_left).clm_apply (C.regular.continuousOn.mono inter_subset_right)
  have hs : χ.source ∩ χ ⁻¹' U ∈ 𝓝 p :=
    ((continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _)
      C.isOpen).mem_nhds ⟨hp,C.mem⟩
  have hF' := hF.comp ((continuousOn_extChartAt _).mono (inter_subset_left (t := χ ⁻¹' U)))
    fun z hz => ⟨χ.map_source hz.1,hz.2⟩
  refine (hF'.continuousAt hs).congr ?_
  filter_upwards [hs] with z hz
  rw [← Current.scalar_entry_deriv_at (hφ.mdifferentiable one_ne_zero z) hz.1,← C.eval hz.1 hz.2]
  rfl

omit [IsManifold I ∞ N] in
theorem chartFlux_smul (z : E) : chartFlux b G (fun p => φ p • V p) a z =
    φ ((extChartAt I a).symm z) • chartFlux b G V a z := by
  by_cases hz : z ∈ (extChartAt I a).target
  · rw [chartFlux,chartFlux,indicator_of_mem hz,indicator_of_mem hz,smul_comm]
    congr 1
    exact map_smul (chartD I a _) _ _
  · rw [chartFlux,chartFlux,indicator_of_notMem hz,indicator_of_notMem hz,smul_zero]

include hφ in
omit [FiniteDimensional ℝ E] in
theorem scalar_chart {p : N} (hp : p ∈ (extChartAt I a).source) :
    ContDiffWithinAt ℝ 1 (φ ∘ (extChartAt I a).symm) (range I) (extChartAt I a p) := by
  have hc : ContDiffOn ℝ 1 (φ ∘ (extChartAt I a).symm) (extChartAt I a).target :=
    contMDiffOn_iff_contDiffOn.mp (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
  exact (hc _ ((extChartAt I a).map_source hp)).mono_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin' hp)

variable {L : Set N} (hL : IsCompact L) (hs : L ⊆ (extChartAt I a).source)
    (h₀ : ∀ p ∉ L, φ p = 0)

include hg hV hφ hL hs h₀ in
theorem chartFlux_regular :
    ContDiffOn ℝ 1 (chartFlux b G (fun p => φ p • V p) a) (range I) := by
  have hz₀ : ∀ p ∉ L, φ p • V p = 0 := fun p hp => by rw [h₀ p hp,zero_smul]
  intro z hz
  by_cases ht : z ∈ (extChartAt I a).target
  · obtain ⟨p,hp,rfl⟩ := (extChartAt I a).surjOn ht
    exact ((scalar_chart hφ hp).smul (chartFlux_differentiable b hg hV hp)).congr
      (fun z _ => chartFlux_smul b z) (chartFlux_smul b _)
  · have hn : z ∉ extChartAt I a '' L := fun ⟨q,hq,he⟩ =>
      ht (he ▸ (extChartAt I a).map_source (hs hq))
    refine contDiffWithinAt_const (c := (0:E)).congr_of_eventuallyEq ?_ (chartFlux_zero b hz₀ hn)
    exact mem_nhdsWithin_of_mem_nhds (mem_of_superset
      ((compact_image hL hs).isClosed.isOpen_compl.mem_nhds hn) fun _ h => chartFlux_zero b hz₀ h)

omit [IsManifold I ∞ N] in
private theorem traceL_smulRight (f : E →L[ℝ] ℝ) (v : E) : traceL (f.smulRight v) = f v :=
  LinearMap.trace_smulRight f.toLinearMap v

include hatlas hV hφ in
theorem chartFlux_smul_trace {p : N} (hp : p ∈ (extChartAt I a).source) :
    traceL (fderivWithin ℝ (chartFlux b G (fun p => φ p • V p) a) (range I) (extChartAt I a p)) =
      metricDensity b (chartMetric I G a (extChartAt I a p)) *
        (φ p * divergence hg V p + mvfderiv I φ p (V p)) := by
  let x := extChartAt I a p
  have ht : x ∈ (extChartAt I a).target := (extChartAt I a).map_source hp
  have hr : x ∈ range I := extChartAt_target_subset_range _ ht
  have hu := I.uniqueDiffOn x hr
  have h₁ := (scalar_chart hφ hp).differentiableWithinAt one_ne_zero
  have h₂ := (chartFlux_differentiable b hg hV hp).differentiableWithinAt one_ne_zero
  have he : chartFlux b G (fun p => φ p • V p) a =
      fun z => (φ ∘ (extChartAt I a).symm) z • chartFlux b G V a z :=
    funext fun z => chartFlux_smul b z
  have hd : fderivWithin ℝ (φ ∘ (extChartAt I a).symm) (range I) x =
      fderivWithin ℝ (φ ∘ (extChartAt I a).symm) (extChartAt I a).target x :=
    fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin' hp) hu
      (h₁.mono (extChartAt_target_subset_range _))
  rw [he,fderivWithin_fun_smul hu h₁ h₂,map_add,map_smul,chartFlux_trace b hg hV hatlas hp,
    traceL_smulRight,chartFlux_apply b G V hp,map_smul]
  have h₃ := Current.scalar_entry_deriv_at (hφ.mdifferentiable one_ne_zero p) hp (V p)
  rw [← hd] at h₃
  rw [h₃,Function.comp_apply,(extChartAt I a).left_inv hp,smul_eq_mul,smul_eq_mul]
  ring

section Integral

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
    [SecondCountableTopology N] [T2Space N]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [SecondCountableTopology N] in
include hL h₀ in
theorem localized_zero {p : N} (hn : p ∉ L) :
    φ p * divergence hg V p + mvfderiv I φ p (V p) = 0 := by
  have he : φ =ᶠ[𝓝 p] fun _ => 0 := (hL.isClosed.isOpen_compl.eventually_mem hn).mono h₀
  have hd : mvfderiv I φ p (V p) = 0 := by
    change mfderiv I 𝓘(ℝ,ℝ) φ p (V p) = 0
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  rw [h₀ p hn,hd,zero_mul,add_zero]

include hatlas hV hφ hL h₀ in
/-- The divergence of a localized field is integrable. -/
theorem divergence_integrable : Integrable
    (fun p => φ p * divergence hg V p + mvfderiv I φ p (V p)) (hg.volumeMeasure b) := by
  haveI := (hg.volumeMeasure_properties b).1
  exact ((hφ.continuous.mul (divergence_continuous b hg hV hatlas)).add
    (field_derivative_continuous hV hφ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hL fun p hp => by_contra fun hn =>
        hp (localized_zero hg hL h₀ hn))

include hatlas hV hφ hL hs h₀ in
/-- The integral of the divergence of a localized field is the coordinate
integral of the trace of its flux density. -/
theorem integral_divergence_chart :
    ∫ p, (φ p * divergence hg V p + mvfderiv I φ p (V p)) ∂hg.volumeMeasure b =
      ∫ z in range I, traceL (fderivWithin ℝ
        (chartFlux b G (fun p => φ p • V p) a) (range I) z) := by
  let f := fun p => φ p * divergence hg V p + mvfderiv I φ p (V p)
  have hsupp : Function.support f ⊆ (extChartAt I a).source := fun p hp =>
    hs (by_contra fun hn => hp (localized_zero hg hL h₀ hn))
  let Z := MetricCoordinates.preferred I a
  obtain ⟨-,he⟩ := DensityChart.integral_chart (X := Z.weighted b hg)
    (hg.volumeMeasure_restrict b Z) (divergence_integrable b hg hV hatlas hφ hL h₀) hsupp
  rw [← he,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero I.isClosed_range.measurableSet
    (extChartAt_target_subset_range (I := I) a) fun z hz => ?_]
  · refine setIntegral_congr_fun Z.source_measurable fun z hz => ?_
    have hz' : z ∈ (extChartAt I a).target := hz
    have ht := chartFlux_smul_trace b hg hV hatlas hφ ((extChartAt I a).map_target hz')
    rw [(extChartAt I a).right_inv hz'] at ht
    change f ((extChartAt I a).symm z) * Z.density b G z = _
    rw [ht,mul_comm]
    exact congrArg (· * _) (congrArg (metricDensity b)
      (MetricCoordinates.preferred_form I G a hz'))
  · have hz₀ : ∀ p ∉ L, φ p • V p = 0 := fun p hp => by rw [h₀ p hp,zero_smul]
    have hn : z ∉ extChartAt I a '' L := fun ⟨q,hq,he⟩ =>
      hz.2 (he ▸ (extChartAt I a).map_source (hs hq))
    have hz₁ : chartFlux b G (fun p => φ p • V p) a =ᶠ[𝓝[range I] z] fun _ => 0 :=
      mem_nhdsWithin_of_mem_nhds (mem_of_superset
        ((compact_image hL hs).isClosed.isOpen_compl.mem_nhds hn)
          fun _ h => chartFlux_zero b hz₀ h)
    rw [hz₁.fderivWithin_eq (chartFlux_zero b hz₀ hn),fderivWithin_fun_const,Pi.zero_apply,
      map_zero]

end Integral

end Cutoff

end Curvature.Coarea
