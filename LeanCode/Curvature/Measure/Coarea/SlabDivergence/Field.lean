import Curvature.Measure.Coarea.Boundary
import Curvature.Geometry.TimeCut.Metric

/-!
# C¹ sections up to the caps

The section of `st:coarea:slab-divergence` is given on the compact slab `A`
only. It is C¹ up to the caps if its components in charts of the ambient
manifold have local C¹ extensions. Pulled back to the restricted slab it is
a C¹ field, and its divergence there is computed by any local extension.
-/

open Filter Set Manifold Module IsManifold
open scoped Topology Manifold ContDiff
noncomputable section

namespace Curvature

open Chart Coarea

section Extensions

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]

/-- A local C¹ extension of the components on `A` of a vector field. -/
structure Coarea.FieldRepOn (I : ModelWithCorners ℝ E H) (A : Set M)
    (V : ∀ p : M, TangentSpace I p) (a p : M) (Y : E → E) (U : Set E) : Prop where
  isOpen : IsOpen U
  mem : extChartAt I a p ∈ U
  regular : ContDiffOn ℝ 1 Y U
  agrees : ∀ z ∈ A, z ∈ (extChartAt I a).source → extChartAt I a z ∈ U →
    Y (extChartAt I a z) = chartD I a z (V z)

/-- A section over `A` is C¹ up to the edge of `A` by local extensions. -/
def Coarea.IsC1FieldOn (I : ModelWithCorners ℝ E H) (A : Set M)
    (V : ∀ p : M, TangentSpace I p) : Prop :=
  ∀ p ∈ A, ∀ a, p ∈ (extChartAt I a).source → ∃ Y U, FieldRepOn I A V a p Y U

/-- A local C¹ extension of a function on `A`. -/
structure Coarea.ScalarRepOn (I : ModelWithCorners ℝ E H) (A : Set M) (f : M → ℝ) (a p : M)
    (F : E → ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  mem : extChartAt I a p ∈ U
  regular : ContDiffOn ℝ 1 F U
  agrees : ∀ z ∈ A, z ∈ (extChartAt I a).source → extChartAt I a z ∈ U →
    F (extChartAt I a z) = f z

/-- A function on `A` is C¹ up to the edge of `A` by local extensions. -/
def Coarea.IsC1ScalarOn (I : ModelWithCorners ℝ E H) (A : Set M) (f : M → ℝ) : Prop :=
  ∀ p ∈ A, ∀ a, p ∈ (extChartAt I a).source → ∃ F U, ScalarRepOn I A f a p F U

theorem Coarea.IsC1Field.on {I : ModelWithCorners ℝ E H} {V : ∀ p : M, TangentSpace I p}
    (hV : IsC1Field I V) (A : Set M) : IsC1FieldOn I A V := by
  intro p _ a ha
  obtain ⟨Y,U,C⟩ := hV p a ha
  exact ⟨Y,U,C.isOpen,C.mem,C.regular,fun _ _ hz hu => C.eval hz hu⟩

end Extensions

namespace TimeCut.Structure

local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] {t : M → ℝ} {K : Time.Domain} (C : Structure I t K)
    {V : ∀ p : M, TangentSpace I p}

/-- A section over the restricted slab as a vector field on it. -/
def pull (V : ∀ p : M, TangentSpace I p) : letI := C.charts
    ∀ p : Cut t K, TangentSpace R p :=
  letI := C.charts
  fun p => (mfderiv R I Subtype.val p).inverse (V p.val)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem push_pull (p : Cut t K) : letI := C.charts
    mfderiv R I Subtype.val p (C.pull V p) = V p.val := by
  letI := C.charts
  exact (C.invertible p).self_apply_inverse _

omit [FiniteDimensional ℝ E] in
theorem pull_regular (hV : IsC1FieldOn I (t ⁻¹' K.carrier) V) : letI := C.charts
    IsC1Field R (C.pull V) := by
  letI := C.charts
  letI := C.manifold
  intro p c hc
  have ha := mem_extChartAt_source (I := I) p.val
  obtain ⟨Y,U,D⟩ := hV p.val p.property p.val ha
  obtain ⟨f,W,F⟩ := C.extensions p c p.val hc ha
  obtain ⟨e,W',ho,hm,he,hfe⟩ := C.forward p c p.val hc ha
  have hf := F.smooth.continuousOn
  let D₁ := (W ∩ f ⁻¹' U) ∩ (W ∩ f ⁻¹' W')
  have hD₁ : IsOpen D₁ :=
    (hf.isOpen_inter_preimage F.isOpen D.isOpen).inter (hf.isOpen_inter_preimage F.isOpen ho)
  have hfp : f (extChartAt R c p) = extChartAt I p.val p.val := F.agrees p hc F.mem
  refine ⟨fun w => fderiv ℝ e (f w) (Y (f w)),D₁,hD₁,⟨⟨F.mem,?_⟩,F.mem,?_⟩,?_,?_⟩
  · rw [mem_preimage,hfp]; exact D.mem
  · rw [mem_preimage,hfp]; exact hm
  · have h₁ : ContDiffOn ℝ 1 (fderiv ℝ e) W' :=
      (he.fderiv_of_isOpen ho (m := ∞) (by simp)).of_le (by simp)
    exact (h₁.comp ((F.smooth.of_le (by simp)).mono fun w hw => hw.2.1)
      fun w hw => hw.2.2).clm_apply
      (D.regular.comp ((F.smooth.of_le (by simp)).mono fun w hw => hw.1.1) fun w hw => hw.1.2)
  · rintro w ⟨hw,hw'⟩
    obtain ⟨z,hz,rfl⟩ := (extChartAt R c).surjOn hw
    have hzW := hw'.1.1
    have hzs := F.mapsTo z hz hzW
    have hfz := F.agrees z hz hzW
    have hzU : extChartAt I p.val z.val ∈ U := hfz ▸ hw'.1.2
    have hzW' : extChartAt I p.val z.val ∈ W' := hfz ▸ hw'.2.2
    rw [vectorEntry_apply hz]
    change fderiv ℝ e (f (extChartAt R c z)) (Y (f (extChartAt R c z))) = _
    rw [hfz,D.agrees z.val z.property hzs hzU]
    have hE : extChartAt R c =ᶠ[𝓝 z] (e ∘ extChartAt I p.val) ∘ Subtype.val := by
      have hv : ContinuousAt (Subtype.val : Cut t K → M) z := continuous_subtype_val.continuousAt
      filter_upwards [hv.preimage_mem_nhds (extChartAt_source_mem_nhds' hzs),
        hv.preimage_mem_nhds ((continuousAt_extChartAt' hzs).preimage_mem_nhds
          (ho.mem_nhds hzW'))] with q hq hq'
      exact (hfe q hq hq').2.symm
    have hde : HasFDerivAt e (fderiv ℝ e (extChartAt I p.val z.val)) (extChartAt I p.val z.val) :=
      ((he.contDiffAt (ho.mem_nhds hzW')).differentiableAt (by simp)).hasFDerivAt
    have hdχ : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p.val) z.val :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hzs)
    have hd := ((hde.hasMFDerivAt.comp z.val hdχ.hasMFDerivAt).comp z
      ((C.smooth.mdifferentiable (by simp) z).hasMFDerivAt)).congr_of_eventuallyEq hE
    have hd' : chartD R c z (C.pull V z) = fderiv ℝ e (extChartAt I p.val z.val)
        (chartD I p.val z.val (mfderiv R I Subtype.val z (C.pull V z))) :=
      DFunLike.congr_fun hd.mfderiv (C.pull V z)
    rw [hd',C.push_pull]

variable {g : BilinearField I M} (hg : IsLorentzian I g) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

/-- The divergence on the restricted slab is computed by every local extension
of the components in every chart of the ambient manifold. -/
theorem pull_divergence (hV : IsC1FieldOn I (t ⁻¹' K.carrier) V) {p : Cut t K} {a : M}
    {G : E → Form E} {W : Set E} (B : MetricRepresentative I g a p.val G W) {Y : E → E}
    {U : Set E} (D : FieldRepOn I (t ⁻¹' K.carrier) V a p.val Y U) : letI := C.charts
    letI := C.manifold
    divergence (C.metric_smooth hg) (C.pull V) p =
      (metricDensity b (G (extChartAt I a p.val)))⁻¹ *
        traceL (fderiv ℝ (fun y => metricDensity b (G y) • Y y) (extChartAt I a p.val)) := by
  letI := C.charts
  letI := C.manifold
  have hG := C.metric_smooth hg
  obtain ⟨_,hP⟩ := hG.representative_spec p
  obtain ⟨f,W₁,F⟩ := C.extensions p p a hP.source B.source
  obtain ⟨Y₁,U₁,D₁⟩ := C.pull_regular hV p p hP.source
  have hdim : finrank ℝ TimeCut.Model = finrank ℝ E := by
    obtain ⟨L,-⟩ := C.invertible p
    rw [← tangent_finrank (I := I) p.val,← tangent_finrank (I := R) p]
    exact L.toLinearEquiv.finrank_eq
  obtain ⟨L,hp,P⟩ := F.metric_pullback (hP.restrict D₁.isOpen D₁.mem)
    (B.restrict D.isOpen D.mem) (C.smooth.mdifferentiable (by simp)) hdim
    (fun z u v => C.metric_apply g z u v)
  let s := ((extChartAt R p).target ∩ L) ∩ (W₁ ∩ U₁)
  have Q : MetricPullbackOn f (hG.representative p) G s L (W ∩ U) :=
    ⟨P.source,P.target,P.smooth,P.unique.inter (F.isOpen.inter D₁.isOpen),
      fun _ h => P.subset h.1,fun _ h => P.mapsTo h.1,hdim,fun _ h => P.metric _ h.1⟩
  have hD (z : Cut t K) (hz : z ∈ (extChartAt R p).source) (hw : extChartAt R p z ∈ W₁)
      (u : TangentSpace R z) : fderiv ℝ f (extChartAt R p z) (chartD R p z u) =
        chartD I a z.val (mfderiv R I Subtype.val z u) :=
    F.deriv hz hw (C.smooth.mdifferentiable (by simp) z) u
  have hvec (z) (hz : z ∈ s) : fderiv ℝ f z (Y₁ z) = Y (f z) := by
    obtain ⟨r,hr,rfl⟩ := (extChartAt R p).surjOn hz.1.1
    have hu := (Q.mapsTo hz).2
    rw [F.agrees _ hr hz.2.1] at hu
    rw [D₁.eval hr hz.2.2,hD r hr hz.2.1,F.agrees _ hr hz.2.1,
      D.agrees r.val r.property (F.mapsTo r hr hz.2.1) hu,C.push_pull]
  have hY := (D₁.regular.contDiffAt (D₁.isOpen.mem_nhds D₁.mem)).differentiableAt one_ne_zero
  have hfp := F.agrees p hP.source F.mem
  have hY' := (D.regular.contDiffAt (D.isOpen.mem_nhds D.mem)).differentiableAt one_ne_zero
  let x := extChartAt I a p.val
  let A : E →L[ℝ] E := fderiv ℝ Y x + christoffel G x (Y x)
  have hx : fderiv ℝ f (extChartAt R p p) (Y₁ (extChartAt R p p)) = Y x := by
    have h' := hvec _ ⟨hp,F.mem,D₁.mem⟩
    rwa [hfp] at h'
  have hdiv (u : TangentSpace R p) : chartD I a p.val (mfderiv R I Subtype.val p
      (hG.vectorDerivative (C.pull V) p u)) =
        A (chartD I a p.val (mfderiv R I Subtype.val p u)) := by
    rw [← hD p hP.source F.mem]
    change fderiv ℝ f _ (chartD R p p (vectorDerivativeInChart R p (hG.representative p)
      (C.pull V) p u)) = _
    rw [D₁.connection hP,Q.direction_map hvec ⟨hp,F.mem,D₁.mem⟩ hY (by rw [hfp]; exact hY'),
      hD p hP.source F.mem,hfp]
    change _ = fderiv ℝ Y x _ + christoffel G x (Y x) _
    rw [B.metric.christoffel_symm B.mem]
  obtain ⟨e₁,he₁⟩ := C.invertible p
  obtain ⟨e₂,he₂⟩ := chartD_invertible I B.source
  let e := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  have hconj : e.conj (hG.vectorDerivative (C.pull V) p).toLinearMap = A.toLinearMap := by
    apply LinearMap.ext
    intro w
    have h' := hdiv (e.symm w)
    rw [← he₁,← he₂] at h'
    have hw : e₂ (e₁ (e.symm w)) = w := e.apply_symm_apply w
    exact h'.trans (congrArg A hw)
  have ht : divergence hG (C.pull V) p = traceL A :=
    (LinearMap.trace_conj' (hG.vectorDerivative (C.pull V) p).toLinearMap e).symm.trans
      (congrArg (LinearMap.trace ℝ E) hconj)
  rw [ht,← B.metric.divergence_density B.mem b hY',mul_comm _ (metricDensity _ _)]
  exact (inv_mul_cancel_left₀ (metricDensity_pos b (B.metric.invertible _ B.mem)).ne' _).symm

end TimeCut.Structure

end Curvature
