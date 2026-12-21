import Curvature.Bel.Phase.Params

/-!
# Compact finiteness and nullity on spatial slices

Lemma 19.39 (`st:fd021-1:phase`). The defining scalar is extended
only to compute a regular-level measure. The optical measure uses
the original side, with a continuous positive density there.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

variable {R : OpticalChart} (P : Phase R)

theorem measurable_O (R : OpticalChart) : MeasurableSet R.O := by
  rw [R.O_eq]; exact R.openW.measurableSet.inter R.allowed_closed.measurableSet

theorem measurable_level (v : ℝ) : MeasurableSet (P.level v) := by
  let W := R.W ∩ P.extension ⁻¹' ({v} : Set ℝ)ᶜ
  have hw : IsOpen W := P.extension_smooth.continuousOn.isOpen_inter_preimage
    R.openW isClosed_singleton.isOpen_compl
  have he : P.level v = R.O \ W := by
    ext x
    exact and_congr_right (fun hx => by simp [W,P.extension_eq hx,R.sub hx])
  rw [he]
  exact (measurable_O R).diff hw.measurableSet

theorem density_continuous (R : OpticalChart) : ContinuousOn R.density R.O := by
  have hg (i j) : ContinuousOn
      (fun p => Chart.gram (R.g p) Region.basis i j) R.O :=
    (R.smoothg.smoothOn.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  have he : ContinuousOn (fun p => (Chart.gram (R.g p) Region.basis).det) R.O := by
    simp only [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => hg _ _)
  rw [R.density_eq]
  exact he.abs.sqrt

theorem weight_continuous : ContinuousOn (fun p => R.density p / P.b p) R.O :=
  (density_continuous R).div P.smoothb.smoothOn.continuousOn (fun _ hx => (P.positive _ hx).ne')

theorem compact_finite (v : ℝ) {K : Set ChartPoint} (hk : IsCompact K)
    (hs : K ⊆ P.level v) : P.measure v K < ⊤ := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [P.level_eq] at hs
  have hi := hs.trans inter_subset_right
  obtain ⟨x,hx,he⟩ := hk.exists_isMaxOn h (P.weight_continuous.mono hi)
  rw [measure,withDensity_apply _ hk.measurableSet,Measure.restrict_restrict hk.measurableSet,
    inter_eq_left.mpr hi]
  refine (setLIntegral_mono (measurable_const (a := ENNReal.ofReal (R.density x / P.b x)))
    (fun p hp => ENNReal.ofReal_le_ofReal (he hp))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((P.ambient v).sigma_finite hk (hs.trans inter_subset_left))

theorem leaf_null {R : Region} (P : Phase R) (t v : ℝ) : R.leafMeasure t (P.level v) = 0 := by
  let S := (fun x : ChartSpace => (t,x)) ⁻¹' P.level v
  have hn : MeasureTheory.volume S = 0 := by
    apply measure_null_of_locally_null
    intro x hx
    have hm : (t,x) ∈ (P.ambient v).Z := ((P.level_eq v).le hx).1
    have hs : x ∈ (P.spatial t v).Z := ⟨hm.1,hm.2⟩
    obtain ⟨_,C,_,hz⟩ := LevelCoordinate.coordinate
      (P.spatial t v).openW ((P.spatial t v).zeros hs)
      (P.spatial t v).smooth ((P.spatial t v).regular _ hs.1 hs.2)
    refine ⟨C.e.source ∩ S,inter_mem (mem_nhdsWithin_of_mem_nhds
      (C.e.open_source.mem_nhds C.mem)) self_mem_nhdsWithin,
      measure_mono_null (fun y hy => ?_) (hz 0)⟩
    exact ⟨hy.1,((P.level_eq v).le hy.2).1.2⟩
  have hm : Measurable (fun x : ChartSpace => (t,x)) := measurable_const.prodMk measurable_id
  rw [Region.leafMeasure,Measure.map_apply hm (P.measurable_level v)]
  apply withDensity_absolutelyContinuous
  exact le_antisymm ((Measure.restrict_le_self S).trans_eq hn) bot_le

end Curvature.Bel.Phase
