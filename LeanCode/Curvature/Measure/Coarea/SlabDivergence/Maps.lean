import Curvature.Measure.Coarea.SlabDivergence.Joint

/-!
# C¹ functions and the product rule up to the boundary

Functions of class `C¹(M;G)` are those with local C¹ extensions in the
charts, `st:coarea:conventions`(C1). The connection and the divergence obey
the product rule for such functions, and the first order quantities are
continuous on the whole manifold.
-/

open Filter Set Manifold Module IsManifold
open scoped Topology Manifold ContDiff
noncomputable section

namespace Curvature.Coarea

open Chart

variable {E H M G G' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {f : M → G} {a p : M} {F : E → G} {U : Set E}

/-- A local C¹ extension of a map in a chart. -/
structure MapRep (I : ModelWithCorners ℝ E H) (f : M → G) (a p : M) (F : E → G) (U : Set E) :
    Prop where
  isOpen : IsOpen U
  mem : extChartAt I a p ∈ U
  regular : ContDiffOn ℝ 1 F U
  agrees : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → F (extChartAt I a z) = f z

/-- `f ∈ C¹(M;G)`, up to the boundary. -/
def IsC1Map (I : ModelWithCorners ℝ E H) (f : M → G) : Prop :=
  ∀ p a, p ∈ (extChartAt I a).source → ∃ F U, MapRep I f a p F U

theorem IsC1Map.linear (hf : IsC1Map I f) (L : G →L[ℝ] G') : IsC1Map I fun p => L (f p) := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  exact ⟨_,U,D.isOpen,D.mem,L.contDiff.comp_contDiffOn D.regular,
    fun z hz hu => congrArg L (D.agrees z hz hu)⟩

theorem IsC1Map.on {f : M → ℝ} (hf : IsC1Map I f) (A : Set M) : IsC1ScalarOn I A f := by
  intro p _ a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  exact ⟨F,U,D.isOpen,D.mem,D.regular,fun z _ hz hu => D.agrees z hz hu⟩

theorem IsC1Map.mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f w : M → R}
    (hf : IsC1Map I f) (hw : IsC1Map I w) : IsC1Map I fun p => f p * w p := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  obtain ⟨K,W,B⟩ := hw p a ha
  exact ⟨_,_,D.isOpen.inter B.isOpen,⟨D.mem,B.mem⟩,(D.regular.mono inter_subset_left).mul
    (B.regular.mono inter_subset_right),fun z hz hu =>
      congrArg₂ (· * ·) (D.agrees z hz hu.1) (B.agrees z hz hu.2)⟩

theorem IsC1Map.log {f : M → ℝ} (hf : IsC1Map I f) (h₀ : ∀ p, f p ≠ 0) :
    IsC1Map I fun p => Real.log (f p) := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  refine ⟨_,U ∩ F ⁻¹' {0}ᶜ,D.regular.continuousOn.isOpen_inter_preimage D.isOpen
    isOpen_compl_singleton,⟨D.mem,?_⟩,(D.regular.mono inter_subset_left).log fun y hy => hy.2,
    fun z hz hu => by rw [D.agrees z hz hu.1]⟩
  rw [mem_preimage,D.agrees p ha D.mem]
  exact h₀ p

theorem _root_.Curvature.SmoothScalar.map {f : M → ℝ} (hf : SmoothScalar I f) : IsC1Map I f := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  exact ⟨F,U,D.isOpen,D.mem,D.smooth.of_le (by simp),D.agrees⟩

theorem _root_.Curvature.SmoothField.c1 {X : ∀ p : M, TangentSpace I p} (hX : SmoothField I X) :
    IsC1Field I X := by
  intro p a ha
  obtain ⟨Y,U,D⟩ := hX p a ha
  exact ⟨Y,U,D.isOpen,D.mem,D.smooth.of_le (by simp),D.agrees⟩

theorem MapRep.move (D : MapRep I f a p F U) {z : M} (hu : extChartAt I a z ∈ U) :
    MapRep I f a z F U := ⟨D.isOpen,hu,D.regular,D.agrees⟩

variable [IsManifold I ∞ M]

theorem MapRep.deriv (D : MapRep I f a p F U) (ha : p ∈ (extChartAt I a).source) :
    HasMFDerivAt I 𝓘(ℝ,G) f p ((fderiv ℝ F (extChartAt I a p)).comp (chartD I a p)) := by
  have hE : f =ᶠ[𝓝 p] F ∘ extChartAt I a := by
    filter_upwards [extChartAt_source_mem_nhds' ha,
      (continuousAt_extChartAt' ha).preimage_mem_nhds (D.isOpen.mem_nhds D.mem)] with z hz hu
    exact (D.agrees z hz hu).symm
  have hd : HasFDerivAt F (fderiv ℝ F (extChartAt I a p)) (extChartAt I a p) :=
    ((D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero).hasFDerivAt
  have hdχ : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) p :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at ha)
  exact (hd.hasMFDerivAt.comp p hdχ.hasMFDerivAt).congr_of_eventuallyEq hE

theorem IsC1Map.differentiable (hf : IsC1Map I f) (p : M) : MDifferentiableAt I 𝓘(ℝ,G) f p := by
  obtain ⟨F,U,D⟩ := hf p p (mem_extChartAt_source p)
  exact (D.deriv (mem_extChartAt_source p)).mdifferentiableAt

theorem IsC1Map.continuous (hf : IsC1Map I f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun p => (hf.differentiable p).continuousAt

theorem IsC1Map.linear_deriv (hf : IsC1Map I f) (L : G →L[ℝ] G') (p : M) (v : TangentSpace I p) :
    mvfderiv I (fun q => L (f q)) p v = L (mvfderiv I f p v) := by
  have h := L.hasFDerivAt.hasMFDerivAt.comp p (hf.differentiable p).hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv v

theorem IsC1Map.mul_deriv {f w : M → ℂ} (hf : IsC1Map I f) (hw : IsC1Map I w) (p : M)
    (v : TangentSpace I p) : mvfderiv I (fun q => f q * w q) p v =
      f p * mvfderiv I w p v + w p * mvfderiv I f p v := by
  obtain ⟨F,U,D⟩ := hf p p (mem_extChartAt_source p)
  obtain ⟨K,W,B⟩ := hw p p (mem_extChartAt_source p)
  have hp := mem_extChartAt_source (I := I) p
  have R : MapRep I (fun q => f q * w q) p p (fun y => F y * K y) (U ∩ W) :=
    ⟨D.isOpen.inter B.isOpen,⟨D.mem,B.mem⟩,(D.regular.mono inter_subset_left).mul
      (B.regular.mono inter_subset_right),fun z hz hu =>
        congrArg₂ (· * ·) (D.agrees z hz hu.1) (B.agrees z hz hu.2)⟩
  have hF := (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero
  have hK := (B.regular.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt one_ne_zero
  have h₁ := DFunLike.congr_fun (R.deriv hp).mfderiv v
  have h₂ : mvfderiv I f p v = fderiv ℝ F (extChartAt I p p) (chartD I p p v) :=
    DFunLike.congr_fun (D.deriv hp).mfderiv v
  have h₃ : mvfderiv I w p v = fderiv ℝ K (extChartAt I p p) (chartD I p p v) :=
    DFunLike.congr_fun (B.deriv hp).mfderiv v
  refine h₁.trans ?_
  rw [h₂,h₃,fderiv_fun_mul hF hK,D.agrees p hp D.mem,B.agrees p hp B.mem]
  rfl

theorem IsC1Map.continuous_along (hf : IsC1Map I f) {X : ∀ p : M, TangentSpace I p}
    (hX : IsC1Field I X) : Continuous fun p => mvfderiv I f p (X p) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨F,U,D⟩ := hf p p hp
  obtain ⟨Y,W,C⟩ := hX p p hp
  have hχ := continuousAt_extChartAt (I := I) p
  have hc : ContinuousAt (fun y => fderiv ℝ F y (Y y)) (extChartAt I p p) :=
    ((D.regular.continuousOn_fderiv_of_isOpen D.isOpen le_rfl).continuousAt
      (D.isOpen.mem_nhds D.mem)).clm_apply
        (C.regular.continuousOn.continuousAt (C.isOpen.mem_nhds C.mem))
  refine (hc.comp (f := extChartAt I p) (x := p) hχ).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,hχ.preimage_mem_nhds
    (D.isOpen.mem_nhds D.mem),hχ.preimage_mem_nhds (C.isOpen.mem_nhds C.mem)] with z hz hu hw
  refine ((DFunLike.congr_fun ((D.move hu).deriv hz).mfderiv (X z)).trans ?_).symm
  change fderiv ℝ F _ (chartD I p z (X z)) = fderiv ℝ F _ (Y (extChartAt I p z))
  rw [C.eval hz hw]

section Fields

variable {X : ∀ p : M, TangentSpace I p} {φ : M → ℝ}

omit [IsManifold I ∞ M] in
theorem FieldRep.smul {Y : E → E} {W : Set E} {K : E → ℝ} (C : FieldRep I X a p Y W)
    (D : MapRep I φ a p K U) :
    FieldRep I (fun q => φ q • X q) a p (fun y => K y • Y y) (W ∩ U) := by
  refine ⟨C.isOpen.inter D.isOpen,⟨C.mem,D.mem⟩,(D.regular.mono inter_subset_right).smul
    (C.regular.mono inter_subset_left),?_⟩
  rintro y ⟨hy,hw,hu⟩
  obtain ⟨z,hz,rfl⟩ := (extChartAt I a).surjOn hy
  dsimp only
  rw [vectorEntry_apply hz,map_smul,D.agrees z hz hu,C.eval hz hw]

omit [IsManifold I ∞ M] in
theorem IsC1Field.smul (hX : IsC1Field I X) (hφ : IsC1Map I φ) :
    IsC1Field I fun q => φ q • X q := by
  intro p a ha
  obtain ⟨Y,W,C⟩ := hX p a ha
  obtain ⟨F,U,D⟩ := hφ p a ha
  exact ⟨_,_,C.smul D⟩

variable [FiniteDimensional ℝ E] {g : BilinearField I M} (hg : SmoothMetric I g)

/-- The product rule for the connection and C¹ data. -/
theorem vectorDerivative_smul (hX : IsC1Field I X) (hφ : IsC1Map I φ) (p : M)
    (v : TangentSpace I p) : hg.vectorDerivative (fun q => φ q • X q) p v =
      mvfderiv I φ p v • X p + φ p • hg.vectorDerivative X p v := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨U,A⟩ := hg.representative_spec p
  obtain ⟨Y,W,C⟩ := hX p p hp
  obtain ⟨F,Q,D⟩ := hφ p p hp
  apply (chartD_invertible I hp).injective
  have hF := (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero
  have hY := (C.regular.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt one_ne_zero
  have hd : mvfderiv I φ p v = fderiv ℝ F (extChartAt I p p) (chartD I p p v) :=
    DFunLike.congr_fun (D.deriv hp).mfderiv v
  have hs : chartD I p p (mvfderiv I φ p v • X p + φ p • hg.vectorDerivative X p v) =
      mvfderiv I φ p v • chartD I p p (X p) + φ p • chartD I p p (hg.vectorDerivative X p v) :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  refine ((C.smul D).connection A v).trans (Eq.trans ?_ hs.symm)
  rw [hd]
  refine Eq.trans ?_ (congrArg (fun x => fderiv ℝ F (extChartAt I p p) (chartD I p p v) •
    chartD I p p (X p) + φ p • x) (C.connection A v)).symm
  rw [← C.eval hp C.mem,← D.agrees p hp D.mem,fderiv_fun_smul hF hY]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,smul_add]
  abel

/-- `Div(φX) = Xφ + φ Div X`. -/
theorem divergence_smul (hX : IsC1Field I X) (hφ : IsC1Map I φ) (p : M) :
    divergence hg (fun q => φ q • X q) p = mvfderiv I φ p (X p) + φ p * divergence hg X p := by
  letI := tangent_finite I p
  let A : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
    (mvfderiv I φ p).toLinearMap.smulRight (X p) + φ p • (hg.vectorDerivative X p).toLinearMap
  have he : (hg.vectorDerivative (fun q => φ q • X q) p).toLinearMap = A :=
    LinearMap.ext fun v => vectorDerivative_smul hg hX hφ p v
  have ht : LinearMap.trace ℝ _ A = mvfderiv I φ p (X p) + φ p * divergence hg X p := by
    rw [map_add,map_smul,LinearMap.trace_smulRight]
    rfl
  exact (congrArg (LinearMap.trace ℝ _) he).trans ht

/-- The metric pairing of C¹ fields is C¹, with the product rule for the connection. -/
theorem pair_jet {Z : ∀ p : M, TangentSpace I p} (hX : IsC1Field I X) (hZ : IsC1Field I Z) :
    IsC1Map I (fun q => g q (X q) (Z q)) ∧ ∀ (p : M) (v : TangentSpace I p),
      mvfderiv I (fun q => g q (X q) (Z q)) p v =
        g p (hg.vectorDerivative X p v) (Z p) + g p (X p) (hg.vectorDerivative Z p v) := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hrep (p a : M) (ha : p ∈ (extChartAt I a).source) {G : E → Form E} {U W W' : Set E}
      {Y K : E → E} (A : MetricRepresentative I g a p G U) (C : FieldRep I X a p Y W)
      (D : FieldRep I Z a p K W') :
      MapRep I (fun q => g q (X q) (Z q)) a p (fun y => G y (Y y) (K y)) (U ∩ (W ∩ W')) := by
    refine ⟨A.metric.isOpen.inter (C.isOpen.inter D.isOpen),⟨A.mem,C.mem,D.mem⟩,
      (((A.metric.smooth.of_le (by simp)).mono inter_subset_left).clm_apply
        (C.regular.mono fun _ h => h.2.1)).clm_apply (D.regular.mono fun _ h => h.2.2),?_⟩
    intro z hz hu
    rw [C.eval hz hu.2.1,D.eval hz hu.2.2]
    exact A.eval hz hu.1 _ _
  constructor
  · intro p a ha
    obtain ⟨G,U,A⟩ := hg.local_extension p a ha
    obtain ⟨Y,W,C⟩ := hX p a ha
    obtain ⟨K,W',D⟩ := hZ p a ha
    exact ⟨_,_,hrep p a ha A C D⟩
  · intro p v
    have hp := mem_extChartAt_source (I := I) p
    obtain ⟨U,A⟩ := hg.representative_spec p
    obtain ⟨Y,W,C⟩ := hX p p hp
    obtain ⟨K,W',D⟩ := hZ p p hp
    let x := extChartAt I p p
    let G := hg.representative p
    let c := chartD I p p
    have hG := (A.metric.smooth.contDiffAt (A.metric.isOpen.mem_nhds A.mem)).differentiableAt
      (by simp)
    have hY := (C.regular.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt one_ne_zero
    have hK := (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero
    have h₁ := DFunLike.congr_fun ((hrep p p hp A C D).deriv hp).mfderiv v
    have hd := (hG.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hK.hasFDerivAt
    refine h₁.trans ?_
    change fderiv ℝ (fun y => G y (Y y) (K y)) x (c v) = _
    rw [hd.fderiv]
    have e₁ : g p (hg.vectorDerivative X p v) (Z p) =
        G x (fderiv ℝ Y x (c v) + christoffel G x (c v) (Y x)) (K x) := by
      rw [← C.connection A v,D.eval hp D.mem]
      exact (A.eval hp A.mem _ _).symm
    have e₂ : g p (X p) (hg.vectorDerivative Z p v) =
        G x (Y x) (fderiv ℝ K x (c v) + christoffel G x (c v) (K x)) := by
      rw [← D.connection A v,C.eval hp C.mem]
      exact (A.eval hp A.mem _ _).symm
    rw [e₁,e₂]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_add,
      A.metric.compatible A.mem]
    ring

theorem continuous_divergence (hatlas : HasChartExtensions I I (id : M → M))
    (hX : IsC1Field I X) : Continuous (divergence hg X) := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ E
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨U,A⟩ := hg.representative_spec p
  obtain ⟨Y,W,C⟩ := hX p p hp
  let R := hg.representative p
  let Z := fun y => metricDensity b (R y) • Y y
  have hχ := continuousAt_extChartAt (I := I) p
  have hρ : ContDiffOn ℝ ∞ (fun y => metricDensity b (R y)) U := A.metric.density_smooth b
  have hZ : ContDiffOn ℝ 1 Z (U ∩ W) := ((hρ.of_le (by simp)).mono inter_subset_left).smul
    (C.regular.mono inter_subset_right)
  have hO := A.metric.isOpen.inter C.isOpen
  have hc : ContinuousAt (fun y => (metricDensity b (R y))⁻¹ * traceL (fderiv ℝ Z y))
      (extChartAt I p p) :=
    ((hρ.continuousOn.continuousAt (A.metric.isOpen.mem_nhds A.mem)).inv₀
      (metricDensity_pos b (A.metric.invertible _ A.mem)).ne').mul
        ((traceL (E := E)).continuous.continuousAt.comp
          ((hZ.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt
            (hO.mem_nhds ⟨A.mem,C.mem⟩)))
  refine (hc.comp (f := extChartAt I p) (x := p) hχ).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,hχ.preimage_mem_nhds
    (A.metric.isOpen.mem_nhds A.mem),hχ.preimage_mem_nhds (C.isOpen.mem_nhds C.mem)]
    with z hz hu hw
  exact (boundary_divergence hg hatlas hX ⟨hz,hu,A.metric,A.agrees⟩
    ⟨C.isOpen,hw,C.regular,C.agrees⟩ b).symm

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- A C¹ field is a C¹ section of the tangent bundle. -/
theorem IsC1Field.contMDiff [IsManifold I 1 M] (hX : IsC1Field I X) :
    ContMDiff I I.tangent 1 (T% X) := by
  intro p
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨Y,W,C⟩ := hX p p hp
  refine (Bundle.contMDiffAt_section p).mpr ?_
  have hχ : ContMDiffAt I 𝓘(ℝ,E) 1 (extChartAt I p) p := contMDiffAt_extChartAt
  have hY : ContMDiffAt I 𝓘(ℝ,E) 1 (Y ∘ extChartAt I p) p :=
    (C.regular.contDiffAt (C.isOpen.mem_nhds C.mem)).contMDiffAt.comp p hχ
  refine hY.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,(continuousAt_extChartAt
    (I := I) p).preimage_mem_nhds (C.isOpen.mem_nhds C.mem)] with z hz hw
  refine Eq.trans ?_ (C.eval hz hw).symm
  have hc : z ∈ (chartAt H p).source := by rwa [extChartAt_source] at hz
  have h₁ := DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt
    (I := I) (x₀ := p) (x := z) hc) (X z)
  refine Eq.trans ?_ h₁
  exact (congrFun (Bundle.Trivialization.coe_linearMapAt_of_mem _
    (by rwa [TangentBundle.trivializationAt_baseSet])) (X z)).symm

end Fields

end Curvature.Coarea
