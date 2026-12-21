import Curvature.Bel.Phase.Params
import Curvature.Bel.Cuts.FaceDensity.Natural
import Curvature.Bel.BoundaryIntegral
import Curvature.Measure.ProductVolume

/-!
# Tonelli on a regular optical patch

Lemma 19.39 (`st:fd021-1:phase`). The time slice of the ambient
parameter integral is the integral for the same defining scalar
on the spatial slice. Both Jacobians use the chart coordinates.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

theorem measurePreserving_split :
    MeasurePreserving split (MeasureTheory.volume.prod MeasureTheory.volume)
      MeasureTheory.volume := by
  have he : split = prependTime 2 := by
    ext z i
    cases i using Fin.cases with
    | zero =>
      exact (prependTime_first z.1 z.2).symm
    | succ i =>
      have hh := concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr z.1) z.2 i
      have ha : Fin.natAdd 1 i = i.succ := by ext; simp; omega
      rw [ha] at hh
      simpa [split,LevelCoordinate.insert,prependTime] using hh.symm
  rw [he]
  exact measurePreserving_prependTime 2

theorem measurable_indicator {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) {f : X → ℝ≥0∞} (hf : Measurable (A.restrict f)) :
    Measurable (A.indicator f) := by
  obtain ⟨g,hg,h₁,h₂⟩ := Boundary.extend_chart hA hf
  have he : A.indicator f = g := by
    funext x
    by_cases h : x ∈ A
    · exact (indicator_of_mem h _).trans (h₁ ⟨x,h⟩).symm
    · exact (indicator_of_notMem h _).trans (h₂ x h).symm
  exact he.symm ▸ hg

theorem lintegral_sigma {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {L : Cuts.Level n V}
    (C : L.Param) {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in C.e.target, f x ∂L.σ) =
      ∫⁻ y in C.Y, ENNReal.ofReal (C.density y) * f (C.X y) := by
  have hm := C.X_smooth.continuousOn.aemeasurable (μ := MeasureTheory.volume) C.openY.measurableSet
  have hw := (C.density_continuous.aemeasurable (μ := MeasureTheory.volume)
    C.openY.measurableSet).ennreal_ofReal
  rw [C.sigma_restrict,lintegral_map' hf.aemeasurable
    (hm.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hw (g := fun y => f (C.X y)) (hf.comp_aemeasurable hm)]
  rfl

namespace Patch

variable {R : OpticalChart} {P : Phase R} {v : ℝ} (C : Patch P v) {f : ChartPoint → ℝ≥0∞}

theorem ambient_integral (hf : Measurable f) :
    (∫⁻ x in C.e.target, f x ∂(P.ambient v).σ) =
      ∫⁻ y in C.Y, ENNReal.ofReal (C.ambientParam.density (split y)) * f (C.X y)
        ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
  rw [← C.ambientParam_target,lintegral_sigma _ hf]
  have hy : C.ambientParam.Y = split '' C.Y := by
    rw [C.ambientParam_Y]
    exact (split.toEquiv.image_eq_preimage_symm C.Y).symm
  have he : MeasurableEmbedding split := split.toHomeomorph.measurableEmbedding
  have hm := measurePreserving_split.restrict_image_emb he C.Y
  rw [hy,← hm.map_eq,he.lintegral_map]
  simp only [C.ambientParam_X,ContinuousLinearEquiv.symm_apply_apply]

theorem local_coarea
    (hd : ∀ t y, (t,y) ∈ C.Y →
      (C.spatialParam t).density y = C.ambientParam.density (split (t,y)))
    (hf : Measurable f) :
    let G (t : ℝ) := ∫⁻ x in (fun x => (t,x)) ⁻¹' C.e.target, f (t,x) ∂(P.spatial t v).σ
    Measurable G ∧ (∫⁻ x in C.e.target, f x ∂(P.ambient v).σ) = ∫⁻ t, G t := by
  intro G
  let J := C.Y.indicator (fun z => ENNReal.ofReal (C.ambientParam.density (split z)) * f (C.X z))
  have hm : Measurable J := by
    have hc : ContinuousOn (fun z => C.ambientParam.density (split z)) C.Y :=
      C.ambientParam.density_continuous.comp split.continuous.continuousOn (fun z hz => by
        rw [C.ambientParam_Y,mem_preimage,ContinuousLinearEquiv.symm_apply_apply]; exact hz)
    exact measurable_indicator C.openY.measurableSet
      ((hc.restrict.measurable.ennreal_ofReal).mul (hf.comp C.X_smooth.continuousOn.restrict.measurable))
  have he (t : ℝ) : G t = ∫⁻ y : Plane, J (t,y) := by
    have ht : Measurable (fun x : ChartSpace => (t,x)) := measurable_const.prodMk measurable_id
    unfold G
    rw [← C.spatialParam_target]
    refine (lintegral_sigma (C.spatialParam t) (hf.comp ht)).trans ?_
    let Y := (C.spatialParam t).Y
    have hk : (∫⁻ y : Plane, J (t,y)) =
        ∫⁻ y in Y, ENNReal.ofReal (C.ambientParam.density (split (t,y))) * f (C.X (t,y)) := by
      rw [← lintegral_indicator (C.spatialParam t).openY.measurableSet]
      rfl
    rw [hk]
    apply setLIntegral_congr_fun (C.spatialParam t).openY.measurableSet
    intro y hy
    have hx : (t,(C.X (t,y)).2) = C.X (t,y) := Prod.ext (C.X_time (y := (t,y)) hy).symm rfl
    dsimp only [Function.comp_apply]
    rw [hd t y hy,C.spatialParam_X,hx]
  rw [funext he]
  refine ⟨hm.lintegral_prod_right' (ν := MeasureTheory.volume),?_⟩
  rw [C.ambient_integral hf,← lintegral_prod J hm.aemeasurable]
  exact (lintegral_indicator C.openY.measurableSet _).symm

end Patch
end Curvature.Bel.Phase
