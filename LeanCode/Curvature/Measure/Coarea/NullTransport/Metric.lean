import Curvature.Measure.Coarea.NullTransport.Section
import Curvature.Measure.Coarea.NullMeasures.Measures

/-!
# Pulling the actual section area back to the transported plane

Proposition 30.23(iv) (`sc:coarea:null-measures`). The two free
columns of Ψ are precisely the derivatives of the section inclusion
composed with the time-restricted chart. This also identifies the
density for Borel integrands supported in its image.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.TransportedChart
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {h : NullSetting (V := V) I g J t P j u}
    [IsManifold I ∞ M] {s : ℝ} {J' : Set ℝ} {W : Set Plane}
    (X : TransportedChart h s J' W)

local notation "R" => (𝓡∂ 3)
local notation "D" => 𝓘(ℝ,Plane)
local notation "B" => 𝓘(ℝ,ℝ × Plane)

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
variable (r : J) (hr : r.val ∈ J')

section NonemptySection
variable [Nonempty (h.sectionDomain r s)]

theorem slice_form {y : Plane} (hy : y ∈ W) :
    letI := (h.embedded r s).charted
    (X.sliceCoordinates r hr).form (inducedField D I (h.sectionInclusion r s) g) y =
      X.form (r.val,y) := by
  letI := (h.embedded r s).charted
  letI := (h.embedded r s).manifold
  let C := X.sliceCoordinates r hr
  let A : Plane → ℝ × Plane := Prod.mk r.val
  have hd : HasFDerivAt A (ContinuousLinearMap.inr ℝ ℝ Plane) y :=
    (hasFDerivAt_const (𝕜 := ℝ) r.val y).prodMk (hasFDerivAt_id _)
  have he : h.sectionInclusion r s ∘ C.toFun =ᶠ[𝓝 y] X.map ∘ A := by
    filter_upwards [X.open_space.mem_nhds hy] with z hz
    exact congrArg Subtype.val (X.slice_apply r hr hz)
  have hc : C.source ∈ 𝓝 y := X.open_space.mem_nhds hy
  have h₁ := (C.parametrization.contMDiffAt hc).mdifferentiableAt one_ne_zero
  have h₂ : A y ∈ X.source := by rw [X.source_eq]; exact ⟨hr,hy⟩
  have h₃ := (X.map_smooth.contMDiffAt (X.source_open.mem_nhds h₂)).mdifferentiableAt (by simp)
  have H := he.mfderiv_eq (I := D) (I' := I)
  rw [mfderiv_comp _ ((h.section_smooth r s).mdifferentiable (by simp) _) h₁,
    mfderiv_comp _ h₃ hd.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hd.fderiv] at H
  ext v w
  rw [MetricCoordinates.form_apply,inducedField_apply]
  change g (h.sectionInclusion r s (C.toFun y))
    ((mfderiv D I (h.sectionInclusion r s) (C.toFun y)).comp (C.paramD y) v)
    ((mfderiv D I (h.sectionInclusion r s) (C.toFun y)).comp (C.paramD y) w) = _
  erw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds hc,H,
    show h.sectionInclusion r s (C.toFun y) = X.map (A y) from he.self_of_nhds]
  rfl

theorem slice_density {y : Plane} (hy : y ∈ W) :
    letI := (h.embedded r s).charted
    (X.sliceCoordinates r hr).density basis (inducedField D I (h.sectionInclusion r s) g) y =
      X.density (r.val,y) := by
  letI := (h.embedded r s).charted
  rw [MetricCoordinates.density,X.slice_form r hr hy,metricDensity_of_positive _
    (fun _ _ => h.metric.symm _ _ _) (X.form_positive (by rw [X.source_eq]; exact ⟨hr,hy⟩))]
  rfl

end NonemptySection

variable [MeasurableSpace M] [BorelSpace M]
    [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {F : Sheet u s → ℝ≥0∞}

include hr in
theorem lintegral_section (hF : Measurable F) (hs : Function.support F ⊆ X.target) :
    (∫⁻ q, F q ∂h.sheetSection s r.val) =
      ∫⁻ y in W, F (X.toFun (r.val,y)) * ENNReal.ofReal (X.density (r.val,y)) := by
  rw [h.lintegral_sheetSection _ _ hF]
  rcases isEmpty_or_nonempty (h.sectionDomain r s) with hempty|hne
  · have hw : W = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨x,_⟩ := X.slice_range r hr hy
      exact isEmptyElim x
    simp only [h.area_empty,hw,Measure.restrict_empty,lintegral_zero_measure]
  letI := (h.embedded r s).charted
  letI := (h.embedded r s).manifold
  let C := X.sliceCoordinates r hr
  have hm := hF.comp (h.sectionToSheet_embedding r s).continuous.measurable
  have ht : Function.support (F ∘ h.sectionToSheet r s) ⊆ C.target := fun _ hx => hs hx
  have H := (h.section_metric r s).toSmoothMetric.lintegral_volumeMeasure basis C hm ht
  refine H.trans ?_
  apply setLIntegral_congr_fun X.open_space.measurableSet
  intro y hy
  dsimp only [Function.comp_apply]
  rw [show h.sectionToSheet r s (C.toFun y) = _ from X.slice_apply r hr hy,
    X.slice_density r hr hy]

end Curvature.Coarea.TransportedChart
