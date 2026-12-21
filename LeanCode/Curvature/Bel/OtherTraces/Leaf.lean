import Curvature.Bel.OtherTraces.Factor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Leaf integration in the comparison chart

Lemma 19.44 (`st:fd021-1:other-traces`). On a compact portion of a
time leaf the spatial projection is bijective onto its image. The
density on that image needs measurability only on the allowed side.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Region

variable (R : Region) (t : ℝ) {K : Set ChartPoint}

theorem projection_leaf (hs : K ⊆ R.leaf t) :
    (fun x : ChartSpace => (t,x)) ⁻¹' K = Prod.snd '' K ∧
    Prod.snd '' K ⊆ R.spatialSlice t ∧ InjOn Prod.snd K := by
  refine ⟨?_,?_,fun _ hx _ hy he => Prod.ext ((hs hx).2.trans (hs hy).2.symm) he⟩
  · ext x
    constructor
    · exact fun h => ⟨(t,x),h,rfl⟩
    · rintro ⟨⟨s,y⟩,hp,rfl⟩
      have ht : s = t := (hs hp).2
      subst s
      exact hp
  · rintro _ ⟨⟨s,y⟩,hp,rfl⟩
    have ht : s = t := (hs hp).2
    subst s
    exact (hs hp).1

theorem leaf_restrict (hk : IsCompact K) (hs : K ⊆ R.leaf t) :
    (R.leafMeasure t).restrict K = ((MeasureTheory.volume.restrict (Prod.snd '' K)).withDensity
      fun x => ENNReal.ofReal (R.leafDensity (t,x))).map (fun x => (t,x)) := by
  obtain ⟨he,hsub,_⟩ := R.projection_leaf t hs
  rw [leafMeasure, Measure.restrict_map measurable_prodMk_left hk.measurableSet,
    he, restrict_withDensity (hk.image continuous_snd).measurableSet,
    Measure.restrict_restrict_of_subset hsub]

theorem leaf_measure_finite (hk : IsCompact K) (hs : K ⊆ R.leaf t) :
    R.leafMeasure t K < ⊤ := by
  rw [← Measure.restrict_apply_univ, R.leaf_restrict t hk hs,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (R.leafDensity_continuous.mono (show K ⊆ R.O from fun _ hp => (hs hp).1))
  refine lt_of_le_of_lt (setLIntegral_mono' (hk.image continuous_snd).measurableSet
    (g := fun _ => ENNReal.ofReal B) ?_) ?_
  · intro x hx
    have h : (t,x) ∈ K := (R.projection_leaf t hs).1.ge hx
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB _ h))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hk.image continuous_snd).measure_lt_top

theorem leaf_integral (hk : IsCompact K) (hs : K ⊆ R.leaf t) (f : ChartPoint → ℝ) :
    (∫ p in K, f p ∂R.leafMeasure t) =
      ∫ x in Prod.snd '' K, R.leafDensity (t,x) * f (t,x) := by
  have hc : ContinuousOn (fun x : ChartSpace => R.leafDensity (t,x)) (Prod.snd '' K) :=
    R.leafDensity_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (R.projection_leaf t hs).2.1
  have hm := (hk.image continuous_snd).measurableSet
  rw [R.leaf_restrict t hk hs, (measurableEmbedding_prodMk_left t).integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ (hc.aemeasurable hm).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun _ =>
    congrArg (· * _) (ENNReal.toReal_ofReal (Real.sqrt_nonneg _)))

end Curvature.Bel.Region
