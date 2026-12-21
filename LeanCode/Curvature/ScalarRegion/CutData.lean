import Curvature.ScalarRegion.CutData.Metric

/-!
# Geometry for scalar cut integration

Definition 124.5 (`st:fm187-1:cut-data`). The graph measure is the
pushforward from the whole spatial ball. Its compact restriction and
the volume of the slab use the induced area and lapse factors, including
at either cap.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.CutData
open Bel

variable (R : CutData) {p : ChartPoint} {x : ChartSpace}

theorem lapse_eq (hp : p ∈ R.O) :
    R.n p = (Real.sqrt (-((R.g p).inverse (ContinuousLinearMap.fst ℝ ℝ ChartSpace)).1))⁻¹ := by
  let dt := ContinuousLinearMap.fst ℝ ℝ ChartSpace
  have hn := R.lapse p hp
  have ht : R.g p (R.T p) = -R.n p • dt :=
    ContinuousLinearMap.ext (fun Y => R.normal p hp Y)
  have he := R.unit p hp
  rw [R.normal p hp] at he
  have hs : R.T p = -R.n p • (R.g p).inverse dt := by
    rw [← map_smul,← ht,(R.invertible hp).inverse_apply_self]
  rw [hs,Prod.smul_fst,smul_eq_mul] at he
  have he' : -((R.g p).inverse dt).1 = (R.n p)⁻¹ ^ 2 := by
    field_simp
    linarith only [he]
  change R.n p = (Real.sqrt (-((R.g p).inverse dt).1))⁻¹
  rw [he',Real.sqrt_sq (inv_pos.mpr hn).le,inv_inv]

theorem smooth_inverse : ChartSmooth R.O (fun p => (R.g p).inverse) := by
  intro p hp
  obtain ⟨U,G,hu,hG,he⟩ := R.metric p hp
  exact ⟨fun q => (G q).inverse,U,hG.isOpen,hu,hG.smooth_inverse,
    fun _ h => congrArg ContinuousLinearMap.inverse (he h)⟩

theorem leafDensity_continuous : ContinuousOn R.leafDensity R.O := by
  refine (R.smooth_density.smoothOn.continuousOn.div R.smoothn.smoothOn.continuousOn
    (fun p hp => (R.lapse p hp).ne')).congr fun p hp => ?_
  rw [Pi.div_apply,R.leaf_factor hp,mul_div_cancel_left₀ _ (R.lapse p hp).ne']

theorem graphDensity_continuous : ContinuousOn R.graphDensity R.B := by
  have hG := R.smoothg.smoothOn.continuousOn.comp R.continuous_graph R.graph_sub
  have hd := R.smoothh.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hc (i : Spatial) : ContinuousOn
      (fun x => column (fderiv ℝ R.h x) (Sobolev.axis i)) R.B :=
    (hd.clm_apply continuousOn_const).prodMk continuousOn_const
  unfold graphDensity areaWeight
  apply ContinuousOn.sqrt
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun _ _ => (hG.clm_apply (hc _)).clm_apply (hc _))

theorem normal_formula (hx : x ∈ R.B) :
    R.T₀ x = -(R.density (R.graph x) / R.graphDensity x) •
      (R.g (R.graph x)).inverse (graphRow (fderiv ℝ R.h x)) := by
  have h := R.graph_factor hx
  have hh : R.g (R.graph x) (R.T₀ x) =
      R.g (R.graph x) (R.T₀ x) timeAxis • graphRow (fderiv ℝ R.h x) :=
    ContinuousLinearMap.ext (R.normal_row (R.graph_ortho x hx))
  rw [h,mul_div_cancel_right₀ _ (R.graphDensity_pos hx).ne',neg_neg,← map_smul,← hh,
    (R.invertible (R.graph_sub hx)).inverse_apply_self]

theorem continuous_normal : ContinuousOn R.T₀ R.B := by
  have hv := R.smooth_inverse.smoothOn.continuousOn.comp R.continuous_graph R.graph_sub
  have hd := R.smoothh.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hr : ContinuousOn (fun x => graphRow (fderiv ℝ R.h x)) R.B :=
    continuousOn_const.sub (hd.clm_comp continuousOn_const)
  have hk := (R.smooth_density.smoothOn.continuousOn.comp R.continuous_graph R.graph_sub).div
    R.graphDensity_continuous (fun _ hx => (R.graphDensity_pos hx).ne')
  exact (hk.neg.smul (hv.clm_apply hr)).congr (fun _ hx => R.normal_formula hx)

theorem graph_measurable : AEMeasurable R.graph R.graphVolume :=
  (R.continuous_graph.aemeasurable isOpen_ball.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem graph_core_measure :
    R.graphMeasure.restrict R.Γc = (R.graphVolume.restrict R.core).map R.graph := by
  have he : R.graph ⁻¹' R.Γc = R.core := by
    exact Set.preimage_image_eq _ (show Function.Injective R.graph from
      fun _ _ h => congrArg Prod.snd h)
  ext S hS
  rw [graphMeasure,Measure.restrict_apply hS,
    Measure.map_apply_of_aemeasurable R.graph_measurable (hS.inter R.graph_compact.measurableSet),
    preimage_inter,he,Measure.map_apply_of_aemeasurable R.graph_measurable.restrict hS,
    Measure.restrict_apply' measurableSet_closedBall]

theorem chart_volume :
    R.dV = (volume.restrict R.O).withDensity
      (fun p => ENNReal.ofReal (R.n p * R.leafDensity p)) :=
  withDensity_congr_ae ((ae_restrict_mem
    (R.open_tube.measurableSet.inter R.closed_allowed.measurableSet)).mono
      fun _ hp => congrArg ENNReal.ofReal (R.leaf_factor hp))

end Curvature.ScalarRegion.CutData
