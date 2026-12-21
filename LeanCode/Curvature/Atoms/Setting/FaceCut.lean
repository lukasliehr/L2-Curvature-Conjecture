import Curvature.Measure.Coarea.NullSetting.Smooth
import Curvature.Atoms.Setting.Strip
import Curvature.Atoms.FaceMeasure

/-!
# Null faces in a restricted strip and in the original coordinates

Definition 105.2 (`st:bobo6:setting`), verification 2. Passing through
the time-cut embedding preserves the actual face, its clock, its null
generator and every section metric. Smoothness is checked with the
extension convention at the two new caps.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace
open TimeCut (Cut restricted)
open Bel.Boundary
local notation "A" => 𝓡∂ 4
local notation "B" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    {g : BilinearField A M} {t : M → ℝ} {a b : ℝ} {K : Time.Domain}
    (C : TimeCut.Structure A t K) {j : N → Cut t K}

local notation "ι" => (Subtype.val : Cut t K → M)

omit [IsManifold (𝓡∂ 4) ∞ M] in
theorem corestrict_charts (he : HasChartExtensions B A (ι ∘ j)) :
    letI := C.charts
    HasChartExtensions B A j := by
  letI := C.charts
  intro p q r hp hr
  have hm := mem_extChartAt_source (I := A) (j p).val
  obtain ⟨f,U,D⟩ := he p q _ hp hm
  obtain ⟨w,V,ho,hv,hw,hh⟩ := C.forward _ _ _ hr hm
  have hmap (z) (hz : z ∈ (extChartAt B q).source)
      (hx : extChartAt B q z ∈ U ∩ f ⁻¹' V) :=
    hh (j z) (D.mapsTo z hz hx.1) (by erw [← D.agrees z hz hx.1]; exact hx.2)
  refine ⟨w ∘ f,U ∩ f ⁻¹' V,D.smooth.continuousOn.isOpen_inter_preimage D.isOpen ho,
    ⟨D.mem,?_⟩, hw.comp (D.smooth.mono inter_subset_left) inter_subset_right,
    fun z hz hx => (hmap z hz hx).1,fun z hz hx => ?_⟩
  · rw [mem_preimage, D.agrees _ hp D.mem]
    exact hv
  · rw [Function.comp_apply,D.agrees _ hz hx.1]
    exact (hmap z hz hx).2

/-- An embedded null face in full coordinates corestricts smoothly. -/
theorem on_cut (h : NullFace A g t a b (ι ∘ j)) :
    letI := C.charts
    NullFace A (C.metric g) (restricted t K) a b j := by
  letI := C.charts
  letI := C.manifold
  have hs := C.corestrict (f := j) le_rfl h.smooth
  have hd (p : N) := mfderiv_comp p (C.smooth.mdifferentiable (by simp) (j p))
    (hs.mdifferentiable (by simp) p)
  refine ⟨by simp, C.lorentzian h.metric, C.smooth_clock h.clock,
    fun p => (C.clockSquare h.metric ((Coarea.scalar_contMDiff h.clock).of_le (by simp)) p).trans_lt
      (h.timelike p.val), h.lt, h.values, Topology.IsEmbedding.of_comp hs.continuous
        continuous_subtype_val h.embedding, hs, corestrict_charts C h.extensions, ?_, ?_, h.boundary⟩
  · intro p
    have H := h.immersion p
    rw [hd] at H
    exact fun _ _ e => H (congrArg (mfderiv A A ι (j p)) e)
  · intro p
    obtain ⟨u,hu,hn⟩ := h.null p
    refine ⟨u,hu,fun v => ?_⟩
    have he := hn v
    rw [hd] at he
    exact he

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- Conversely no original face of the cut is excluded by the ambient
formulation of the family. -/
theorem of_cut (hg : IsLorentzian A g) (ht : SmoothScalar A t)
    (htime : ∀ q, clockSquare A g t q < 0) :
    letI := C.charts
    NullFace A (C.metric g) (restricted t K) a b j → NullFace A g t a b (ι ∘ j) := by
  letI := C.charts
  letI := C.manifold
  intro h
  have hd (p : N) := mfderiv_comp p (C.smooth.mdifferentiable (by simp) (j p))
    (h.smooth.mdifferentiable (by simp) p)
  refine ⟨by simp,hg,ht,htime,h.lt,h.values,Topology.IsEmbedding.subtypeVal.comp h.embedding,
    C.smooth.comp h.smooth,C.extensions.comp h.extensions,?_,?_,h.boundary⟩
  · intro p
    rw [hd]
    exact (C.invertible _).injective.comp (h.immersion p)
  · intro p
    obtain ⟨u,hu,hn⟩ := h.null p
    refine ⟨u,hu,fun v => ?_⟩
    rw [hd]
    exact hn v

variable (h : NullFace A g t a b ((Subtype.val : Cut t K → M) ∘ j)) [IsManifold (𝓡∂ 3) ∞ N]

theorem cut_generator (p : N) :
    letI := C.charts
    letI := C.manifold
    mfderiv A A ι (j p) ((on_cut C h).L p) = h.L p := by
  letI := C.charts
  letI := C.manifold
  have hl := on_cut C h
  apply h.unique p
  · intro v
    rw [mfderiv_comp p (C.smooth.mdifferentiable (by simp) _) (hl.smooth.mdifferentiable (by simp) _)]
    exact hl.orthogonal p v
  · have H := hl.pairing p
    rw [C.metric_apply, C.normal h.metric ((Coarea.scalar_contMDiff h.clock).of_le (by simp))] at H
    exact H

theorem cut_section_metric (s : ℝ) :
    letI := C.charts
    letI := (h.charts s).charted
    let k := j ∘ (Subtype.val : Section (t ∘ (ι ∘ j)) s → N)
    inducedField S A k (C.metric g) = inducedField S A (ι ∘ k) g := by
  letI := C.charts
  letI := C.manifold
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  intro k
  have hk : ContMDiff S A ∞ k := (on_cut C h).smooth.comp (h.charts s).smooth
  funext p
  ext u v
  rw [inducedField_apply, inducedField_apply, C.metric_apply,
    mfderiv_comp (f := k) p (C.smooth.mdifferentiable (by simp) _)
      (hk.mdifferentiable (by simp) _)]
  rfl

private theorem volume_congr {P : Type*} [TopologicalSpace P] [ChartedSpace Plane P]
    [IsManifold 𝓘(ℝ,Plane) ∞ P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {G G' : BilinearField S P} (hg : IsRiemannian S G) (hg' : IsRiemannian S G') (he : G = G') :
    hg.toSmoothMetric.volumeMeasure planeBasis = hg'.toSmoothMetric.volumeMeasure planeBasis := by
  subst G'
  rfl

variable [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

theorem cut_area (s : ℝ) :
    letI := C.charts
    letI := C.manifold
    (on_cut C h).area s = h.area s := by
  letI := C.charts
  letI := C.manifold
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  letI : SecondCountableTopology (Section (t ∘ (ι ∘ j)) s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact @volume_congr (Section (t ∘ (ι ∘ j)) s) _ (h.charts s).charted
    (h.charts s).manifold _ _ _ _ _
    ((on_cut C h).section_metric s) (h.section_metric s) (cut_section_metric C h s)

/-- The surface measure includes precisely the original lapse on all
sections. The endpoints have the same section metrics as before. -/
theorem cut_measure :
    letI := C.charts
    letI := C.manifold
    (on_cut C h).faceMeasure = h.faceMeasure := by
  letI := C.charts
  letI := C.manifold
  apply Measure.ext_of_lintegral
  intro f hf
  rw [((on_cut C h).disintegrate hf).2, (h.disintegrate hf).2]
  apply lintegral_congr
  intro s
  refine Eq.trans ?_ (congrArg (fun μ : Measure (Section (t ∘ (ι ∘ j)) s) =>
    ∫⁻ q, f q.val * ENNReal.ofReal ((lapse A g t ∘ ι ∘ j) q.val) ∂μ) (cut_area C h s))
  refine lintegral_congr fun p => ?_
  exact congrArg (fun r => f p.val * ENNReal.ofReal r)
    (C.lapse h.metric ((Coarea.scalar_contMDiff h.clock).of_le (by simp)) (j p.val))

end Curvature.Atoms.NullFace
