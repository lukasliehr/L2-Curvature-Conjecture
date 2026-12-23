import Curvature.Optical.Buffer.LabelMeasures
import Curvature.Optical.MassiveShear.Differentiation.Sheets
import Curvature.Optical.PhaseSlab.AngularObjects

/-!
# The measures of a face in its transported chart

For `st:fd115-2:massive` and `st:a19-shear-sector:comparison`. A chart of a whole cut differs from
the optical chart by a diffeomorphism of the labels. So it is the restriction of a global chart of
the slice whose first coordinate is the phase, and the induced area of the cut is the push-forward
of `J dy`. The norms of the prepared faces are therefore the norms on the sections and the faces of
the slab for `dA_t` and `dt dA_t`, for all functions, measurable or not.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open NormalizedPhase (label label_fst)
open PhaseSlab (face planeBasis sectionArea)
open Sharp (X slab)
open Sharp.Frame (basis)

/-- Norms for the push-forward by a map which is continuous and injective on a set of full
measure. The function need not be measurable. -/
theorem eLpNorm_push {α β F : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [T2Space β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] [TopologicalSpace F] [ContinuousENorm F] {s : Set α}
    (hs : MeasurableSet s) {Φ : α → β} (hc : ContinuousOn Φ s) (hi : InjOn Φ s) {μ : Measure α}
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (g : β → F) (p : ℝ≥0∞) :
    eLpNorm g p (μ.map Φ) = eLpNorm (g ∘ Φ) p μ := by
  have h₁ := MeasurableEmbedding.subtype_coe hs
  have h₂ : (μ.comap ((↑) : s → α)).map (↑) = μ := by
    rw [h₁.map_comap,Subtype.range_coe,Measure.restrict_eq_self_of_ae_mem hμ]
  have h₃ : AEMeasurable Φ μ := by
    have h := hc.aemeasurable (μ := μ) hs
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h
  have h₄ : μ.map Φ = (μ.comap ((↑) : s → α)).map (s.restrict Φ) := by
    have h := AEMeasurable.map_map_of_aemeasurable (μ := μ.comap ((↑) : s → α)) (g := Φ)
      (by rwa [h₂]) h₁.measurable.aemeasurable
    rw [h₂] at h
    exact h
  rw [h₄,(hc.measurableEmbedding hs hi).eLpNorm_map_measure]
  conv_rhs => rw [← h₂,h₁.eLpNorm_map_measure]
  rfl

/-- A global chart of a slice whose first coordinate is the phase. -/
theorem Geometry.Coordinates.leaf_chart {S : ℝ} {G : Geometry S} (h : G.Coordinates) {t : ℝ}
    (ht : t ∈ Icc 0 S) (θ : Sphere) :
    ∃ e : (ℝ × X) ≃ₘ[ℝ] Space, ∀ z, G.phase.u (t,e z,θ) = z.1 := by
  obtain ⟨e,he⟩ := h.diffeo t ht θ
  let l := label (planeBasis θ)
  refine ⟨l.toDiffeomorph.trans e.symm,fun z => ?_⟩
  have h₁ : NormalData.Ψ G.phase.u t θ (e.symm (l z)) = l z := by
    rw [← he]
    exact e.apply_symm_apply _
  exact (congrArg (fun w => w.fst) h₁).trans (label_fst _ z)

/-- The area of a cut in any chart of the whole cut. -/
theorem Geometry.Coordinates.section_area {S : ℝ} {G : Geometry S} (h : G.Coordinates) {t v : ℝ}
    (ht : t ∈ Icc 0 S) {θ : Sphere} {κ : X → Space} (hκ : ContDiff ℝ ∞ κ)
    (hi : ∀ y, Function.Injective (fderiv ℝ κ y))
    (hb : BijOn κ univ {x | G.phase.u (t,x,θ) = v}) :
    (volume.withDensity fun y => ENNReal.ofReal √(Buffer.areaMatrix (G.slab.h t) κ univ
      (EuclideanSpace.basisFun (Fin 2) ℝ) y).det).map κ = sectionArea G.phase t v θ := by
  obtain ⟨e,he⟩ := h.leaf_chart ht θ
  let φ (y : X) : X := (e.symm (κ y)).2
  have h₁ (y : X) : e (v,φ y) = κ y := by
    have h₂ : (e.symm (κ y)).1 = v := by
      rw [← he,e.apply_symm_apply]
      exact hb.mapsTo (mem_univ y)
    have h₃ : (v,φ y) = e.symm (κ y) := Prod.ext h₂.symm rfl
    rw [h₃,e.apply_symm_apply]
  have h₀ : ContDiff ℝ ∞ e := e.contMDiff.contDiff
  have hφ : ContDiff ℝ ∞ φ := contDiff_snd.comp (e.symm.contMDiff.contDiff.comp hκ)
  have hφb : Function.Bijective φ := by
    refine ⟨fun y z hy => hb.injOn (mem_univ y) (mem_univ z) ?_,fun w => ?_⟩
    · rw [← h₁,← h₁,hy]
    · obtain ⟨y,-,hy⟩ := hb.surjOn (he (v,w) : G.phase.u (t,e (v,w),θ) = v)
      refine ⟨y,?_⟩
      change (e.symm (κ y)).2 = w
      rw [hy,e.symm_apply_apply]
  have hφi (y : X) : Function.Injective (fderiv ℝ φ y) := fun a b hab => hi y (by
    have h₂ : κ = (fun z => e (v,z)) ∘ φ := funext fun y => (h₁ y).symm
    have h₃ : DifferentiableAt ℝ (fun z => e (v,z)) (φ y) :=
      (h₀.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (φ y)
    rw [h₂,fderiv_comp y h₃ (hφ.differentiable (by simp) y)]
    exact congrArg (fderiv ℝ (fun z => e (v,z)) (φ y)) hab)
  have hl : IsLocalDiffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ φ := fun z =>
    chart_inverse (by simp) hφ.contMDiff (by
      rw [mfderiv_eq_fderiv]
      exact ⟨hφi z,(LinearMap.injective_iff_surjective (f := (fderiv ℝ φ z).toLinearMap)).mp
        (hφi z)⟩)
  let d : X ≃ₘ[ℝ] X := hl.diffeomorphOfBijective hφb
  let e' : (ℝ × X) ≃ₘ[ℝ] Space :=
    { toFun := fun z => e (z.1,d z.2)
      invFun := fun x => ((e.symm x).1,d.symm (e.symm x).2)
      left_inv := fun z => by simp
      right_inv := fun x => by simp
      contMDiff_toFun := (h₀.comp (contDiff_fst.prodMk
        (d.contMDiff.contDiff.comp contDiff_snd))).contMDiff
      contMDiff_invFun := ((contDiff_fst.comp e.symm.contMDiff.contDiff).prodMk
        (d.symm.contMDiff.contDiff.comp
          (contDiff_snd.comp e.symm.contMDiff.contDiff))).contMDiff }
  have hY : (fun y => e' (v,y)) = κ := funext h₁
  rw [PhaseSlab.sectionArea_eq G.phase ht (mem_univ θ),
    Buffer.level_area (PhaseSlab.regular G.phase ht (mem_univ θ)) e' (fun z => he _) v,hY]

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) {t : ℝ}

/-- The chart is injective and continuous on the closed face. -/
theorem chart_injOn : InjOn F.Φ (ClosedData.cylinder 0 S X) := F.bijective.injOn

theorem chart_continuousOn : ContinuousOn F.Φ (ClosedData.cylinder 0 S X) :=
  continuousOn_fst.prodMk (F.P.continuous.mono fun _ hz => ⟨hz,mem_univ _⟩)

section Section

variable (ht : t ∈ Icc 0 S)
include ht

/-- At a fixed time the chart is a smooth bijection onto the cut. -/
theorem slice_contDiff : ContDiff ℝ ∞ fun y => F.x (t,y) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  have h₁ := (F.along (z := (t,y)) (ClosedData.mem (p := (t,y)) ht)).chart
  have h₂ : ContDiffWithinAt ℝ ∞ (fun y : X => (t,y)) univ y :=
    (contDiff_const.prodMk contDiff_id).contDiffWithinAt
  have h₃ := h₁.comp y h₂ fun y _ => ClosedData.mem (p := (t,y)) ht
  exact contDiffWithinAt_univ.mp (contDiff_snd.contDiffAt.comp_contDiffWithinAt y h₃)

theorem slice_covers : BijOn (fun y => F.x (t,y)) univ {x | G.phase.u (t,x,θ) = v} := by
  have hb := F.bijective
  refine ⟨fun y _ => (hb.mapsTo (ClosedData.mem (p := (t,y)) ht)).2,fun y _ y' _ he => ?_,
    fun x hx => ?_⟩
  · exact congrArg Prod.snd (hb.injOn (ClosedData.mem (p := (t,y)) ht)
      (ClosedData.mem (p := (t,y')) ht) (Prod.ext rfl he))
  · obtain ⟨⟨s,y⟩,_,hy⟩ := hb.surjOn (a := (t,x)) ⟨ht,hx⟩
    obtain rfl : s = t := congrArg Prod.fst hy
    exact ⟨y,mem_univ y,congrArg Prod.snd hy⟩

/-- The push-forward of `J dy` is the area of the cut. -/
theorem area_section (hc : G.Coordinates) :
    (F.setting.area t).map (fun y => F.x (t,y)) = sectionArea G.phase t v θ := by
  have hi (y : X) : Function.Injective (fderiv ℝ (fun y => F.x (t,y)) y) := by
    have h := F.P.immersion (t,y) ⟨ClosedData.mem (p := (t,y)) ht,mem_univ _⟩
    rwa [mfderiv_eq_fderiv] at h
  rw [← hc.section_area ht (F.slice_contDiff ht) hi (F.slice_covers ht)]
  refine congrArg (fun J => (volume.withDensity J).map fun y => F.x (t,y)) (funext fun y => ?_)
  refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ENNReal.ofReal √M.det) ?_
  ext i j
  rw [Buffer.areaMatrix_apply,F.setting.gram_apply,← F.Z_eq]
  simp only [basis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rfl

/-- The sectional norms are the norms on the cut for `dA_t`. -/
theorem leaf_eq (hc : G.Coordinates) (p : ℝ≥0∞) (g : ℝ × Space → ℝ) :
    F.leaf p g t = eLpNorm (fun x => g (t,x)) p (sectionArea G.phase t v θ) := by
  rw [← F.area_section ht hc]
  exact (eLpNorm_push .univ (F.slice_contDiff ht).continuous.continuousOn (F.slice_covers ht).injOn
    (ae_of_all _ mem_univ) (fun x => g (t,x)) p).symm

end Section

private theorem slab_eq : slab S = volume.restrict (ClosedData.cylinder 0 S X) :=
  Sharp.slab_closed S

private theorem cylinder_measurable : MeasurableSet (ClosedData.cylinder 0 S X) :=
  measurableSet_Icc.prod .univ

/-- The push-forward of `J dt dy` is the measure `dt dA_t` of the face. -/
theorem area_face (hc : G.Coordinates) :
    (CutTrace.areaSlab F.setting).map F.Φ = face G.phase v θ := by
  have hΦ : AEMeasurable F.Φ (slab S) :=
    slab_eq (S := S) ▸ F.chart_continuousOn.aemeasurable cylinder_measurable
  have hJ : AEMeasurable (fun z => ENNReal.ofReal (F.setting.J z)) (slab S) :=
    slab_eq (S := S) ▸ (F.setting.J_smooth.continuousOn.aemeasurable
      cylinder_measurable).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [PhaseSlab.lintegral_face G.phase hf v θ,CutTrace.areaSlab,Buffer.lintegral_push hJ hΦ hf]
  refine (lintegral_prod _ (hJ.mul (hf.comp_aemeasurable hΦ))).trans ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hm : Measurable fun y => F.x (t,y) := (F.slice_contDiff ht).continuous.measurable
  have hd : AEMeasurable (fun y => ENNReal.ofReal (F.setting.J (t,y))) volume := by
    have h : Continuous fun y => F.setting.J (t,y) :=
      F.setting.J_smooth.continuousOn.comp_continuous (by fun_prop) fun y => ⟨ht,mem_univ y⟩
    exact h.measurable.ennreal_ofReal.aemeasurable
  rw [← F.area_section ht hc]
  exact (Buffer.lintegral_push hd hm.aemeasurable (hf.comp measurable_prodMk_left)).symm

/-- Norms on a face for times in a set are norms in the chart, for functions with values in any
normed or extended nonnegative type. -/
theorem face_norm {E : Type*} [TopologicalSpace E] [ContinuousENorm E] (hc : G.Coordinates)
    {I : Set ℝ} (hI : MeasurableSet I) (p : ℝ≥0∞) (g : ℝ × Space → E) :
    eLpNorm g p ((face G.phase v θ).restrict (I ×ˢ univ)) =
      eLpNorm (g ∘ F.Φ) p ((CutTrace.areaSlab F.setting).restrict (I ×ˢ univ)) := by
  have hs : ∀ᵐ z ∂CutTrace.areaSlab F.setting, z ∈ ClosedData.cylinder 0 S X :=
    withDensity_absolutelyContinuous _ _
      (slab_eq (S := S) ▸ ae_restrict_mem cylinder_measurable)
  have hΦ : AEMeasurable F.Φ (CutTrace.areaSlab F.setting) := by
    have h := F.chart_continuousOn.aemeasurable (μ := CutTrace.areaSlab F.setting)
      cylinder_measurable
    rwa [Measure.restrict_eq_self_of_ae_mem hs] at h
  rw [← F.area_face hc,Measure.restrict_map_of_aemeasurable hΦ (hI.prod .univ)]
  exact eLpNorm_push cylinder_measurable F.chart_continuousOn F.chart_injOn
    (ae_restrict_of_ae hs) g p

/-- The bulk norms are the norms on the face for `dt dA_t`. -/
theorem bulk_eq (hc : G.Coordinates) (p : ℝ≥0∞) (g : ℝ × Space → ℝ) :
    F.bulk p g = eLpNorm g p (face G.phase v θ) := by
  have h := F.face_norm hc .univ p g
  simp only [univ_prod_univ,Measure.restrict_univ] at h
  exact h.symm

end Face
end Curvature.Optical.MassiveShear
