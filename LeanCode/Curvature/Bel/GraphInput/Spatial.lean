import Curvature.Bel.GraphInput.Projection
import Curvature.Bel.Cuts.FaceDensity.Natural
import Curvature.Measure.ChartDensity.Glue

/-!
# Projecting a compact portion of a regular face

The restriction of σ is carried to ordinary spatial Lebesgue measure
when the time derivative has absolute value one. It suffices that the
projection be injective on the compact set itself. The area formula
applies on the corresponding measurable set in each face chart.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts

open GraphInput

variable {ι : Type*} [Fintype ι] {d : Data ι} {i : ι} (C : FaceChart d i)

theorem Level.Param.spatial_jacobian {y : ChartSpace} (hy : y ∈ C.Y)
    (ht : |fderiv ℝ (d.f i) (C.X y) (1,0)| = 1) :
    C.density y = |(fderiv ℝ (Prod.snd ∘ C.X) y).det| := by
  let z : ChartPoint := (0,y)
  let L := ContinuousLinearMap.fst ℝ ℝ ChartSpace
  have he : DifferentiableAt ℝ C.e z :=
    (C.smooth.contDiffAt (C.e.open_source.mem_nhds (C.zero_mem hy))).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (d.f i) (C.e z) :=
    ((d.smooth i).contDiffAt ((d.openW i).mem_nhds (d.Z_sub i (C.X_level hy)))).differentiableAt
      (by simp)
  have hp : d.f i ∘ C.e =ᶠ[𝓝 z] L :=
    (C.e.open_source.eventually_mem (C.zero_mem hy)).mono fun u hu => C.level u hu
  have h := hp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hf he,L.hasFDerivAt.fderiv] at h
  have hX : HasFDerivAt C.X ((fderiv ℝ C.e z).comp GraphInput.spatial) y :=
    he.hasFDerivAt.comp y GraphInput.spatial.hasFDerivAt
  have hv : fderiv ℝ (Prod.snd ∘ C.X) y =
      proj.comp ((fderiv ℝ C.e z).comp GraphInput.spatial) := (proj.hasFDerivAt.comp y hX).fderiv
  rw [C.density_eq,hv]
  exact det_level _ _ (fun u => DFunLike.congr_fun h u) ht

theorem Level.Param.spatial_apply {B : Set ChartPoint} (hm : MeasurableSet B)
    (hb : B ⊆ d.Z i) (hc : B ⊆ C.e.target)
    (hd : ∀ p ∈ B, |fderiv ℝ (d.f i) p (1,0)| = 1) (hj : InjOn Prod.snd B) :
    d.σ i B = MeasureTheory.volume (Prod.snd '' B) := by
  let U := C.Y ∩ C.X ⁻¹' B
  have hu : MeasurableSet U := by
    have hm' := (continuousOn_iff_continuous_restrict.mp C.X_smooth.continuousOn).measurable hm
    have he : U = Subtype.val '' ((C.Y.restrict C.X) ⁻¹' B) := by
      ext y
      exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨z,hz,rfl⟩; exact ⟨z.2,hz⟩⟩
    rw [he]
    exact (MeasurableEmbedding.subtype_coe C.openY.measurableSet).measurableSet_image' hm'
  have he : (Prod.snd ∘ C.X) '' U = Prod.snd '' B := by
    refine Subset.antisymm (image_subset_iff.mpr fun y hy => ⟨C.X y,hy.2,rfl⟩) ?_
    rintro _ ⟨p,hp,rfl⟩
    have ht := C.left (hc hp) (hb hp).2
    exact ⟨C.free p,⟨C.free_mem (hc hp),show C.X _ ∈ B by rwa [ht]⟩,congrArg Prod.snd ht⟩
  have hf (y) (hy : y ∈ U) :
      HasFDerivWithinAt (Prod.snd ∘ C.X) (fderiv ℝ (Prod.snd ∘ C.X) y) U y :=
    ((C.X_smooth.snd.contDiffAt (C.openY.mem_nhds hy.1)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn (Prod.snd ∘ C.X) U := by
    intro x hx y hy he
    exact (C.right hx.1).symm.trans ((congrArg C.free (hj hx.2 hy.2 he)).trans (C.right hy.1))
  have ha := C.X_smooth.continuousOn.aemeasurable (μ := MeasureTheory.volume) C.openY.measurableSet
  have hw := (C.density_continuous.aemeasurable (μ := MeasureTheory.volume) C.openY.measurableSet).ennreal_ofReal
  have hs : (d.σ i).restrict C.e.target B = d.σ i B := by
    rw [Measure.restrict_apply hm,inter_eq_self_of_subset_left hc]
  rw [← hs,Data.sigma_restrict C,Measure.map_apply_of_aemeasurable
    (ha.mono_ac (withDensity_absolutelyContinuous _ _)) hm,withDensity_apply₀ _
      (ha.nullMeasurableSet_preimage hm),Measure.restrict_restrict₀
      (ha.nullMeasurableSet_preimage hm)]
  rw [inter_comm,← he,← lintegral_abs_det_fderiv_eq_addHaar_image MeasureTheory.volume hu hf hi]
  exact setLIntegral_congr_fun hu fun y hy =>
    congrArg ENNReal.ofReal (C.spatial_jacobian hy.1 (hd _ hy.2))

theorem Data.spatial (d : Data ι) (i : ι) {K : Set ChartPoint} (hk : IsCompact K)
    (hs : K ⊆ d.Z i) (hd : ∀ p ∈ K, |fderiv ℝ (d.f i) p (1,0)| = 1)
    (hj : InjOn Prod.snd K) :
    ((d.σ i).restrict K).map Prod.snd = MeasureTheory.volume.restrict (Prod.snd '' K) := by
  have hh (x : ChartSpace) : ∃ U : Set ChartSpace, IsOpen U ∧ x ∈ U ∧
      ∀ B, MeasurableSet B → B ⊆ U →
        ((d.σ i).restrict K).map Prod.snd B = MeasureTheory.volume.restrict (Prod.snd '' K) B := by
    by_cases hx : x ∈ Prod.snd '' K
    · obtain ⟨p,hp,rfl⟩ := hx
      obtain ⟨C,hC,_⟩ := d.face_chart i (hs hp)
      let U := (Prod.snd '' (K ∩ C.e.targetᶜ))ᶜ
      have hu : IsOpen U :=
        ((hk.inter_right C.e.open_target.isClosed_compl).image continuous_snd).isClosed.isOpen_compl
      have he : p.2 ∈ U := by
        rintro ⟨q,hq,h⟩
        exact hq.2 ((hj hp hq.1 h.symm) ▸ hC)
      refine ⟨U,hu,he,?_⟩
      intro B hm hb
      let S := Prod.snd ⁻¹' B ∩ K
      have hsub : S ⊆ C.e.target := by
        intro q hq
        exact by_contra fun hn => hb hq.1 ⟨q,⟨hq.2,hn⟩,rfl⟩
      rw [Measure.map_apply measurable_snd hm,Measure.restrict_apply (measurable_snd hm),
        Measure.restrict_apply hm,C.spatial_apply ((measurable_snd hm).inter hk.measurableSet)
          (inter_subset_right.trans hs) hsub (fun _ h => hd _ h.2) (hj.mono inter_subset_right),
        image_preimage_inter]
    · refine ⟨(Prod.snd '' K)ᶜ,(hk.image continuous_snd).isClosed.isOpen_compl,hx,?_⟩
      intro B hm hb
      have h₁ : Prod.snd ⁻¹' B ∩ K = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun p hp => hb hp.1 ⟨p,hp.2,rfl⟩
      have h₂ : B ∩ Prod.snd '' K = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy => hb hy.1 hy.2
      rw [Measure.map_apply measurable_snd hm,Measure.restrict_apply (measurable_snd hm),
        Measure.restrict_apply hm,h₁,h₂,measure_empty,measure_empty]
  choose U ho hp he using hh
  exact measure_ext_of_open_cover ho (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x,hp x⟩) he

end Curvature.Bel.Cuts
