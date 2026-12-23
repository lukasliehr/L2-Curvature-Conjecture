import Curvature.Measure.Coarea.SlabDivergence.Field
import Curvature.Measure.Coarea.SlabDivergence.Chart

/-!
# Derivatives of sections over the compact slab

The divergence and the directional derivative of `st:coarea:slab-divergence`
are taken within the compact slab `A` in the preferred ambient chart. They
are given by every local C¹ extension in every chart, and agree with the
ambient operators for fields and functions which are C¹ on the whole slab.
-/

open Filter Set Manifold Module IsManifold
open scoped Topology Manifold ContDiff
noncomputable section

namespace Curvature

open Chart Coarea

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The image of `A` in the preferred chart at `p`. -/
def Coarea.chartPart (I : ModelWithCorners ℝ E H) (A : Set M) (p : M) : Set E :=
  (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' A

/-- The divergence of a section over `A`, with derivatives within `A`. -/
def Coarea.divergenceOn (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (A : Set M)
    (V : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  (metricDensity (stdOrthonormalBasis ℝ E) (chartMetric I g p (extChartAt I p p)))⁻¹ *
    traceL (fderivWithin ℝ (chartFlux (stdOrthonormalBasis ℝ E) g V p) (chartPart I A p)
      (extChartAt I p p))

/-- The derivative of a function on `A` along a section, with derivatives within `A`. -/
def Coarea.derivativeOn (I : ModelWithCorners ℝ E H) (A : Set M) (f : M → ℝ)
    (V : ∀ p : M, TangentSpace I p) (p : M) : ℝ :=
  fderivWithin ℝ (f ∘ (extChartAt I p).symm) (chartPart I A p) (extChartAt I p p)
    (chartD I p p (V p))

namespace TimeCut.Structure

local notation "R" => (𝓡∂ 4)

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {t : M → ℝ} {K : Time.Domain}
    (C : Structure I t K) {V : ∀ p : M, TangentSpace I p}

include C in
omit [FiniteDimensional ℝ E] in
theorem chartPart_unique (p : Cut t K) :
    UniqueDiffWithinAt ℝ (chartPart I (t ⁻¹' K.carrier) p.val) (extChartAt I p.val p.val) := by
  letI := C.charts
  letI := C.manifold
  have hp := mem_extChartAt_source (I := R) p
  have ha := mem_extChartAt_source (I := I) p.val
  obtain ⟨f,W,F⟩ := C.extensions p p p.val hp ha
  let x := extChartAt R p p
  have hx : x ∈ (extChartAt R p).target := (extChartAt R p).map_source hp
  have hu : UniqueDiffWithinAt ℝ ((extChartAt R p).target ∩ W) x :=
    (uniqueDiffOn_extChartAt_target p x hx).inter (F.isOpen.mem_nhds F.mem)
  have hd : HasFDerivAt f (fderiv ℝ f x) x :=
    ((F.smooth.contDiffAt (F.isOpen.mem_nhds F.mem)).differentiableAt (by simp)).hasFDerivAt
  have hs : Function.Surjective (fderiv ℝ f x) := by
    intro v
    obtain ⟨u,rfl⟩ := (chartD_invertible I ha).surjective v
    obtain ⟨w,rfl⟩ := (C.invertible p).surjective u
    exact ⟨chartD R p p w,F.deriv hp F.mem (C.smooth.mdifferentiable (by simp) p) w⟩
  have h₁ := hd.hasFDerivWithinAt.uniqueDiffWithinAt hu hs.denseRange
  rw [F.agrees p hp F.mem] at h₁
  refine h₁.mono ?_
  rintro _ ⟨w,⟨hw,hwW⟩,rfl⟩
  obtain ⟨z,hz,rfl⟩ := (extChartAt R p).surjOn hw
  have hm := F.mapsTo z hz hwW
  rw [F.agrees z hz hwW]
  refine ⟨(extChartAt I p.val).map_source hm,?_⟩
  rw [mem_preimage,(extChartAt I p.val).left_inv hm]
  exact z.property

variable {g : BilinearField I M} (hg : IsLorentzian I g)

include C in
/-- The derivatives within the slab are those of any local extension. -/
theorem divergenceOn_extension {p : Cut t K} {G : E → Form E} {W : Set E}
    (B : MetricRepresentative I g p.val p.val G W) {Y : E → E} {U : Set E}
    (D : FieldRepOn I (t ⁻¹' K.carrier) V p.val p.val Y U) :
    divergenceOn I g (t ⁻¹' K.carrier) V p.val =
      (metricDensity (stdOrthonormalBasis ℝ E) (G (extChartAt I p.val p.val)))⁻¹ *
        traceL (fderiv ℝ (fun y => metricDensity (stdOrthonormalBasis ℝ E) (G y) • Y y)
          (extChartAt I p.val p.val)) := by
  let b := stdOrthonormalBasis ℝ E
  let χ := extChartAt I p.val
  let x := χ p.val
  have hx : x ∈ χ.target := mem_extChartAt_target p.val
  have he : ∀ y ∈ chartPart I (t ⁻¹' K.carrier) p.val, y ∈ U ∩ W →
      chartFlux b g V p.val y = metricDensity b (G y) • Y y := by
    rintro y ⟨hy,hyA⟩ ⟨hyU,hyW⟩
    have hz : χ.symm y ∈ χ.source := χ.map_target hy
    have hxy : χ (χ.symm y) = y := χ.right_inv hy
    have h₁ := chartFlux_apply b g V hz
    have h₂ := D.agrees (χ.symm y) hyA hz (by rw [hxy]; exact hyU)
    rw [← h₂,hxy] at h₁
    rw [h₁,B.agrees ⟨hy,hyW⟩]
  have hxA : x ∈ chartPart I (t ⁻¹' K.carrier) p.val := ⟨hx,by
    rw [mem_preimage,χ.left_inv (mem_extChartAt_source p.val)]
    exact p.property⟩
  have ho := D.isOpen.inter B.metric.isOpen
  have hd : DifferentiableAt ℝ (fun y => metricDensity b (G y) • Y y) x :=
    (((B.metric.density_smooth b).contDiffAt (B.metric.isOpen.mem_nhds B.mem)).differentiableAt
      (by simp)).smul ((D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt
        one_ne_zero)
  have hf : fderivWithin ℝ (chartFlux b g V p.val) (chartPart I (t ⁻¹' K.carrier) p.val) x =
      fderiv ℝ (fun y => metricDensity b (G y) • Y y) x := by
    rw [← hd.fderivWithin (C.chartPart_unique p)]
    refine Filter.EventuallyEq.fderivWithin_eq ?_ (he x hxA ⟨D.mem,B.mem⟩)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ho.mem_nhds ⟨D.mem,B.mem⟩)] with y hy hu using he y hy hu
  rw [divergenceOn]
  change (metricDensity b (chartMetric I g p.val x))⁻¹ * traceL (fderivWithin ℝ
    (chartFlux b g V p.val) (chartPart I (t ⁻¹' K.carrier) p.val) x) = _
  rw [hf,B.agrees ⟨hx,B.mem⟩]

include hg in
/-- The divergence within the slab is the divergence of the restricted slab. -/
theorem divergenceOn_pull (hV : IsC1FieldOn I (t ⁻¹' K.carrier) V) (p : Cut t K) :
    letI := C.charts
    letI := C.manifold
    divergenceOn I g (t ⁻¹' K.carrier) V p.val =
      divergence (C.metric_smooth hg) (C.pull V) p := by
  letI := C.charts
  letI := C.manifold
  have ha := mem_extChartAt_source (I := I) p.val
  obtain ⟨Y,U,D⟩ := hV p.val p.property p.val ha
  obtain ⟨G,W,B⟩ := hg.toSmoothMetric.local_extension p.val p.val ha
  rw [C.divergenceOn_extension B D,C.pull_divergence hg (stdOrthonormalBasis ℝ E) hV B D]

include C hg in
/-- The divergence is computed by every local extension in every chart. -/
theorem divergenceOn_eq (hV : IsC1FieldOn I (t ⁻¹' K.carrier) V) {p : Cut t K} {a : M}
    {G : E → Form E} {W : Set E} (B : MetricRepresentative I g a p.val G W) {Y : E → E}
    {U : Set E} (D : FieldRepOn I (t ⁻¹' K.carrier) V a p.val Y U)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) :
    divergenceOn I g (t ⁻¹' K.carrier) V p.val =
      (metricDensity b (G (extChartAt I a p.val)))⁻¹ *
        traceL (fderiv ℝ (fun y => metricDensity b (G y) • Y y) (extChartAt I a p.val)) := by
  rw [C.divergenceOn_pull hg hV,C.pull_divergence hg b hV B D]

include C in
/-- For a field which is C¹ on the ambient manifold the divergence is the ambient one. -/
theorem divergenceOn_field (hatlas : HasChartExtensions I I (id : M → M)) (hV : IsC1Field I V)
    (p : Cut t K) : divergenceOn I g (t ⁻¹' K.carrier) V p.val =
      divergence hg.toSmoothMetric V p.val := by
  have ha := mem_extChartAt_source (I := I) p.val
  obtain ⟨Y,U,D⟩ := hV p.val p.val ha
  obtain ⟨G,W,B⟩ := hg.toSmoothMetric.local_extension p.val p.val ha
  rw [C.divergenceOn_extension B ⟨D.isOpen,D.mem,D.regular,fun _ _ hz hu => D.eval hz hu⟩,
    boundary_divergence hg.toSmoothMetric hatlas hV B D (stdOrthonormalBasis ℝ E)]

omit [FiniteDimensional ℝ E] in
theorem scalar_pull {f : M → ℝ} {p : Cut t K} {a : M} (ha : p.val ∈ (extChartAt I a).source)
    {F : E → ℝ} {U : Set E} (D : ScalarRepOn I (t ⁻¹' K.carrier) f a p.val F U) :
    letI := C.charts
    HasMFDerivAt R 𝓘(ℝ,ℝ) (f ∘ Subtype.val) p ((fderiv ℝ F (extChartAt I a p.val)).comp
      ((chartD I a p.val).comp (mfderiv R I Subtype.val p))) := by
  letI := C.charts
  have hv : ContinuousAt (Subtype.val : Cut t K → M) p := continuous_subtype_val.continuousAt
  have hE : f ∘ Subtype.val =ᶠ[𝓝 p] F ∘ (extChartAt I a ∘ Subtype.val) := by
    filter_upwards [hv.preimage_mem_nhds (extChartAt_source_mem_nhds' ha),
      hv.preimage_mem_nhds ((continuousAt_extChartAt' ha).preimage_mem_nhds
        (D.isOpen.mem_nhds D.mem))] with q hq hq'
    exact (D.agrees q.val q.property hq hq').symm
  have hd : HasFDerivAt F (fderiv ℝ F (extChartAt I a p.val)) (extChartAt I a p.val) :=
    ((D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero).hasFDerivAt
  have hdχ : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) p.val :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at ha)
  exact (hd.hasMFDerivAt.comp p (hdχ.hasMFDerivAt.comp p
    (C.smooth.mdifferentiable (by simp) p).hasMFDerivAt)).congr_of_eventuallyEq hE

include C in
omit [FiniteDimensional ℝ E] in
theorem derivativeOn_extension {f : M → ℝ} {p : Cut t K} {F : E → ℝ} {U : Set E}
    (D : ScalarRepOn I (t ⁻¹' K.carrier) f p.val p.val F U) :
    derivativeOn I (t ⁻¹' K.carrier) f V p.val =
      fderiv ℝ F (extChartAt I p.val p.val) (chartD I p.val p.val (V p.val)) := by
  let χ := extChartAt I p.val
  let x := χ p.val
  have he : ∀ y ∈ chartPart I (t ⁻¹' K.carrier) p.val, y ∈ U → (f ∘ χ.symm) y = F y := by
    rintro y ⟨hy,hyA⟩ hyU
    have hxy : χ (χ.symm y) = y := χ.right_inv hy
    have h₂ := D.agrees (χ.symm y) hyA (χ.map_target hy) (by rw [hxy]; exact hyU)
    rw [hxy] at h₂
    exact h₂.symm
  have hxA : x ∈ chartPart I (t ⁻¹' K.carrier) p.val := ⟨mem_extChartAt_target p.val,by
    rw [mem_preimage,χ.left_inv (mem_extChartAt_source p.val)]
    exact p.property⟩
  have hd := (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero
  rw [derivativeOn,← hd.fderivWithin (C.chartPart_unique p)]
  refine DFunLike.congr_fun (Filter.EventuallyEq.fderivWithin_eq ?_ (he x hxA D.mem)) _
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (D.isOpen.mem_nhds D.mem)]
    with y hy hu using he y hy hu

include C in
omit [FiniteDimensional ℝ E] in
/-- The directional derivative is computed by every local extension in every chart. -/
theorem derivativeOn_eq {f : M → ℝ} (hf : IsC1ScalarOn I (t ⁻¹' K.carrier) f) {p : Cut t K}
    {a : M} (ha : p.val ∈ (extChartAt I a).source) {F : E → ℝ} {U : Set E}
    (D : ScalarRepOn I (t ⁻¹' K.carrier) f a p.val F U) :
    derivativeOn I (t ⁻¹' K.carrier) f V p.val =
      fderiv ℝ F (extChartAt I a p.val) (chartD I a p.val (V p.val)) := by
  letI := C.charts
  have hp := mem_extChartAt_source (I := I) p.val
  obtain ⟨F₁,U₁,D₁⟩ := hf p.val p.property p.val hp
  have h := DFunLike.congr_fun ((C.scalar_pull hp D₁).mfderiv.symm.trans
    (C.scalar_pull ha D).mfderiv) (C.pull V p)
  change fderiv ℝ F₁ _ (chartD I p.val p.val (mfderiv R I Subtype.val p (C.pull V p))) =
    fderiv ℝ F _ (chartD I a p.val (mfderiv R I Subtype.val p (C.pull V p))) at h
  rw [C.push_pull] at h
  rw [C.derivativeOn_extension D₁,h]

end TimeCut.Structure

end Curvature
