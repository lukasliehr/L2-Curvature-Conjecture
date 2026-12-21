import Curvature.Bel.Cutoff
import Curvature.Sobolev.Fourier

/-!
# Disintegration of a null boundary chart

Last step of Lemma 19.23(c) (`st:bel:boundary`). The parametrization
and the leaf area density need only be continuous in the open box.
The pushforward for a fixed time is the induced area viewed as a
measure on the hypersurface.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Bel.Boundary

local notation "D" => Sobolev.Domain 2

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {Φ : ℝ × D → M} {a b : ℝ} {Y : Set D} {w : ℝ × D → ℝ} {n : M → ℝ} {μ : Measure M}

omit [TopologicalSpace M] [BorelSpace M] in
theorem extend_chart {U : Set M} (hU : MeasurableSet U) {f : U → ℝ≥0∞}
    (hf : Measurable f) :
    ∃ F : M → ℝ≥0∞, Measurable F ∧ (∀ p : U, F p = f p) ∧ ∀ p ∉ U, F p = 0 := by
  classical
  exact ⟨fun p => if h : p ∈ U then f ⟨p,h⟩ else 0,
    hf.dite measurable_const hU,fun p => dif_pos p.2,fun _ hp => dif_neg hp⟩

def sliceArea (Φ : ℝ × D → M) (Y : Set D) (w : ℝ × D → ℝ) (t : ℝ) : Measure M :=
  Measure.map (fun y => Φ (t,y))
    ((volume.restrict Y).withDensity fun y => ENNReal.ofReal (w (t,y)))

theorem slice_integral (hY : IsOpen Y) (hΦ : ContinuousOn Φ (Ioo a b ×ˢ Y))
    (hw : ContinuousOn w (Ioo a b ×ˢ Y)) {t : ℝ} (ht : t ∈ Ioo a b)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂sliceArea Φ Y w t) =
      ∫⁻ y in Y, F (Φ (t,y)) * ENNReal.ofReal (w (t,y)) := by
  have hc : Continuous (fun y : D => (t,y)) := continuous_const.prodMk continuous_id
  have hm : MapsTo (fun y : D => (t,y)) Y (Ioo a b ×ˢ Y) := fun _ hy => ⟨ht,hy⟩
  have hx : AEMeasurable (fun y => Φ (t,y)) (volume.restrict Y) :=
    (hΦ.comp hc.continuousOn hm).aemeasurable hY.measurableSet
  have hd : AEMeasurable (fun y => ENNReal.ofReal (w (t,y))) (volume.restrict Y) :=
    ((hw.comp hc.continuousOn hm).aemeasurable hY.measurableSet).ennreal_ofReal
  rw [sliceArea,lintegral_map' hF.aemeasurable
    (hx.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hd (g := fun y => F (Φ (t,y)))
      (hF.comp_aemeasurable hx)]
  exact lintegral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem chartIntegral (hY : IsOpen Y) (hΦ : ContinuousOn Φ (Ioo a b ×ˢ Y))
    (hw : ContinuousOn w (Ioo a b ×ˢ Y)) (hn : Continuous n)
    (hp : ∀ z ∈ Ioo a b ×ˢ Y, 0 ≤ n (Φ z))
    (hμ : ∀ F : M → ℝ≥0∞, Measurable F →
      (∫⁻ p in Φ '' (Ioo a b ×ˢ Y), F p ∂μ) =
        ∫⁻ z in Ioo a b ×ˢ Y, F (Φ z) * ENNReal.ofReal (n (Φ z) * w z) ∂(volume.prod volume))
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    let F (p : M) := f p * ENNReal.ofReal (n p)
    let G (t : ℝ) := ∫⁻ p, F p ∂sliceArea Φ Y w t
    (∫⁻ p in Φ '' (Ioo a b ×ˢ Y), f p ∂μ) =
      (∫⁻ t in Ioo a b, ∫⁻ y in Y, F (Φ (t,y)) * ENNReal.ofReal (w (t,y))) ∧
    (∫⁻ p in Φ '' (Ioo a b ×ˢ Y), f p ∂μ) = (∫⁻ t in Ioo a b, G t) ∧
    Measurable ((Ioo a b).restrict G) := by
  classical
  intro F G
  let U := Ioo a b ×ˢ Y
  let J := U.indicator (fun z => F (Φ z) * ENNReal.ofReal (w z))
  have hu : MeasurableSet U := measurableSet_Ioo.prod hY.measurableSet
  have hF : Measurable F := hf.mul hn.measurable.ennreal_ofReal
  have hJ : Measurable J := by
    have hc := (continuousOn_iff_continuous_restrict.mp hΦ).measurable
    have hv := (continuousOn_iff_continuous_restrict.mp hw).measurable
    have hm : Measurable (U.restrict fun z => F (Φ z) * ENNReal.ofReal (w z)) :=
      (hF.comp hc).mul hv.ennreal_ofReal
    obtain ⟨K,hK,hi,ho⟩ := extend_chart hu hm
    have e : J = K := by
      funext z
      by_cases hz : z ∈ U
      · exact (indicator_of_mem hz _).trans (hi ⟨z,hz⟩).symm
      · exact (indicator_of_notMem hz _).trans (ho z hz).symm
    exact e.symm ▸ hK
  have hi (t : ℝ) (ht : t ∈ Ioo a b) :
      (∫⁻ y : D, J (t,y)) = ∫⁻ y in Y, F (Φ (t,y)) * ENNReal.ofReal (w (t,y)) := by
    rw [← lintegral_indicator hY.measurableSet]
    refine lintegral_congr_ae (.of_forall fun y => ?_)
    simp [J, U, Set.indicator,ht]
  have hg (t : ℝ) (ht : t ∈ Ioo a b) : G t = ∫⁻ y : D, J (t,y) :=
    (slice_integral hY hΦ hw ht hF).trans (hi t ht).symm
  have he : (∫⁻ p in Φ '' U, f p ∂μ) = ∫⁻ t in Ioo a b, ∫⁻ y : D, J (t,y) := by
    rw [hμ f hf, ← lintegral_indicator measurableSet_Ioo]
    have ht : (Ioo a b).indicator (fun t => ∫⁻ y : D, J (t,y)) =
        fun t => ∫⁻ y : D, J (t,y) := by
      funext t
      by_cases h : t ∈ Ioo a b
      · exact indicator_of_mem h _
      · simp [J,U,Set.indicator,h]
    rw [ht,← lintegral_prod J hJ.aemeasurable]
    unfold J
    rw [lintegral_indicator hu]
    refine setLIntegral_congr_fun hu fun z hz => ?_
    rw [ENNReal.ofReal_mul (hp z hz),← mul_assoc]
  refine ⟨he.trans (setLIntegral_congr_fun measurableSet_Ioo hi),
    he.trans (setLIntegral_congr_fun measurableSet_Ioo fun t ht => (hg t ht).symm),?_⟩
  have hm : (Ioo a b).restrict G = fun t : Ioo a b => ∫⁻ y : D, J (t,y) :=
    funext fun t => hg t t.property
  rw [hm]
  exact (hJ.lintegral_prod_right' (ν := volume)).comp measurable_subtype_coe

end Curvature.Bel.Boundary
