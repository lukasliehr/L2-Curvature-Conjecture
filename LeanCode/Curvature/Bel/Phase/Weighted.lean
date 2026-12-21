import Curvature.Bel.Phase.Global

/-!
# Metric factors in optical disintegration

Lemma 19.39 (`st:fd021-1:phase`). Insert the metric-volume to
phase-lapse ratio on the original chart. The spatial density has
one further inverse lapse. The product integral retains every
allowed time, including the terminal singleton.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

variable {R : Region} (P : Phase R) (v : ℝ) {f : ChartPoint → ℝ≥0∞}

def weighted (f : ChartPoint → ℝ≥0∞) :=
  R.O.indicator (fun p => ENNReal.ofReal (R.density p / P.b p) * f p)

theorem weighted_measurable (hf : Measurable f) : Measurable (P.weighted f) :=
  measurable_indicator (measurable_O R)
    (P.weight_continuous.restrict.measurable.ennreal_ofReal.mul (hf.comp measurable_subtype_coe))

theorem weighted_integral (hf : Measurable f) :
    (∫⁻ p, f p ∂P.measure v) = ∫⁻ p, P.weighted f p ∂(P.ambient v).σ := by
  have hw := (P.weight_continuous.aemeasurable (μ := (P.ambient v).σ)
    (measurable_O R)).ennreal_ofReal
  rw [measure,lintegral_withDensity_eq_lintegral_mul₀ hw hf.aemeasurable,
    weighted,lintegral_indicator (measurable_O R)]
  rfl

theorem area_integral (t : ℝ) (hf : Measurable f) :
    (∫⁻ p, f p * ENNReal.ofReal (R.n p) ∂P.area t v) =
      ∫⁻ x, P.weighted f (t,x) ∂(P.spatial t v).σ := by
  let V := R.spatialSlice t
  let X := fun x : ChartSpace => (t,x)
  let μ := (P.spatial t v).σ
  have hi : MeasurableEmbedding X := measurableEmbedding_prodMk_left _
  have hx : Continuous X := continuous_const.prodMk continuous_id
  have hv : MeasurableSet V := (R.toShape.spatialSlice_open R.openW t).measurableSet
  have hn := R.smoothn.smoothOn.continuousOn.comp (s := V) hx.continuousOn (fun _ h => h)
  have hw := P.weight_continuous.comp (s := V) hx.continuousOn (fun _ h => h)
  have ha := ((hw.div hn (fun _ h => (R.lapse _ h).1.ne')).aemeasurable
    (μ := μ) hv).ennreal_ofReal
  have hb := ((hf.comp hi.measurable).aemeasurable (μ := μ.restrict V)).mul
    ((hn.aemeasurable hv).ennreal_ofReal)
  have he : (fun x => P.weighted f (t,x)) =
      V.indicator (fun x => ENNReal.ofReal (R.density (X x) / P.b (X x)) * f (X x)) := rfl
  rw [area,hi.lintegral_map,he,lintegral_indicator hv]
  change (∫⁻ x, (f ∘ X) x * ENNReal.ofReal ((R.n ∘ X) x)
    ∂(μ.restrict V).withDensity _) = _
  refine (lintegral_withDensity_eq_lintegral_mul₀ ha hb).trans ?_
  apply setLIntegral_congr_fun hv
  intro x h
  have hp := (R.lapse (X x) h).1
  change ENNReal.ofReal (R.density (X x) / P.b (X x) / R.n (X x)) *
      (f (X x) * ENNReal.ofReal (R.n (X x))) = _
  rw [mul_left_comm,← ENNReal.ofReal_mul' hp.le,div_mul_cancel₀ _ hp.ne',mul_comm]

theorem weighted_coarea
    (hd : ∀ (C : Patch P v) t y, (t,y) ∈ C.Y →
      (C.spatialParam t).density y = C.ambientParam.density (split (t,y)))
    (hf : Measurable f) :
    Measurable (fun t => ∫⁻ p, f p * ENNReal.ofReal (R.n p) ∂P.area t v) ∧
      (∫⁻ p, f p ∂P.measure v) =
      ∫⁻ t, ∫⁻ p, f p * ENNReal.ofReal (R.n p) ∂P.area t v := by
  simp_rw [P.area_integral v _ hf,P.weighted_integral v hf]
  exact P.coarea_sigma v hd (P.weighted_measurable hf)

end Curvature.Bel.Phase
