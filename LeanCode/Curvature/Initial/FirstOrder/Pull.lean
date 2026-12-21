import Curvature.Initial.FirstOrder.Trace
import Curvature.Initial.GraphMeasures.Bounds
import Curvature.Initial.GraphMeasures.Inverse

/-!
# Differential of the smooth product pullback

For `st:fd067-1:graph-first-order`, the trace input uses a sum
of squares for the three coordinate derivatives. The chart
operator norm costs at most four, and replacing that norm by the
three-column length costs at most two.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Label Ambient Plane Field Φ)
open Continuity (times box region)
open GraphMeasures (Data DY)
open Sobolev (Gradient axis)
set_option maxHeartbeats 500000

variable {b : ℝ} {g : Field} {f dt : Label → ℝ}

theorem prod_interior (b : ℝ) :
    interior (box b) = Ioo (-2) b ×ˢ (univ : Set Plane) := by
  rw [box,Parabolic.Graph.strip,times,interior_prod_eq,interior_Icc,interior_univ]

theorem product_interior (b : ℝ) :
    product b = volume.restrict (interior (box b)) := by
  rw [prod_interior,product_eq,Measure.volume_eq_prod,← Measure.restrict_prod_eq_prod_univ]
  exact congrArg (fun m : Measure ℝ => m.prod (volume : Measure Plane))
    (Measure.restrict_congr_set Ioo_ae_eq_Icc.symm)

theorem maps (b : ℝ) (f : Label → ℝ) : MapsTo (Φ f) (box b) (region b f) :=
  mapsTo_image _ _

theorem maps_interior (h : Data b g f dt) :
    MapsTo (Φ f) (interior (box b)) (interior (region b f)) := by
  rw [prod_interior]
  exact fun w hw => interior_maximal
    (image_mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)) h.rising.open_image
    (mem_image_of_mem _ hw)

theorem dy_eq {w : Label} (hw : w ∈ interior (box b)) (v : Label) :
    fderiv ℝ (Φ f) w v = DY b f w (WithLp.toLp 2 v) := by
  change _ = fderivWithin ℝ (Φ f) (box b) w v
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hw)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

private def columns : (Label →L[ℝ] E) →L[ℝ] WithLp 2 (E × Gradient 2 E) :=
  LinearMap.toContinuousLinearMap {
    toFun D := WithLp.toLp 2 (D (1,0),WithLp.toLp 2 fun i => D (0,axis i))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

omit [FiniteDimensional ℝ E] in
theorem pull_smooth (h : Data b g f dt) {U : Ambient → E} (hu : ContDiffOn ℝ 1 U (region b f)) :
    ContDiffOn ℝ 1 (U ∘ Φ f) (box b) :=
  hu.comp (h.smooth_graph.of_le (by simp)) (maps b f)

private theorem diff_columns {u : Label → E} {w : Label} (hd : DifferentiableAt ℝ u w) :
    ProductTrace.diff u w = columns (fderiv ℝ u w) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · exact (hd.hasFDerivAt.comp_hasDerivAt w.1
      ((hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2))).deriv
  · exact DFunLike.congr_fun (hd.hasFDerivAt.comp w.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).fderiv (axis i)

theorem diff_measurable (hb : -1 ≤ b) {u : Label → E} (hu : ContDiffOn ℝ 1 u (box b)) :
    AEStronglyMeasurable (ProductTrace.diff u) (product b) := by
  have hh := hu.continuousOn_fderivWithin (Continuity.box_unique (by linarith : -2 < b)) le_rfl
  have hc : ContinuousOn (fun w => columns (fderivWithin ℝ u (box b) w)) (box b) :=
    columns.continuous.comp_continuousOn hh
  refine (hc.aestronglyMeasurable (GraphMeasures.measurable_box b)).congr ?_
  change _ =ᵐ[product b] _
  rw [product_interior]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with w hw
  have hm := mem_interior_iff_mem_nhds.mp hw
  rw [fderivWithin_of_mem_nhds hm,diff_columns ((hu.contDiffAt hm).differentiableAt one_ne_zero)]

private theorem columns_bound (D : Label →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ v, ‖D v‖ ≤ c * ‖WithLp.toLp 2 v‖) : ‖columns D‖ ≤ 2*c := by
  have ht : ‖D (1,0)‖ ≤ c := by
    have hh := hD (1,0)
    simpa [WithLp.prod_norm_eq_of_L2] using hh
  have hs (i : Fin 2) : ‖D (0,axis i)‖ ≤ c := by
    have hh := hD (0,axis i)
    simpa [WithLp.prod_norm_eq_of_L2,axis] using hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2,Sobolev.gradient_norm_sq,Fin.sum_univ_two]
  change ‖D (1,0)‖^2 + (‖D (0,axis 0)‖^2 + ‖D (0,axis 1)‖^2) ≤ _
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
    pow_le_pow_left₀ (norm_nonneg _) (hs 0) 2,pow_le_pow_left₀ (norm_nonneg _) (hs 1) 2,
    sq_nonneg c]

theorem product_derivative (h : Data b g f dt) {U : Ambient → E}
    (hu : ContDiffOn ℝ 1 U (region b f)) :
    eLpNorm (ProductTrace.diff (U ∘ Φ f)) 2 (product b) ≤
      8 * eLpNorm (fderiv ℝ U ∘ Φ f) 2 (product b) := by
  rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
  rw [product_interior]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with w hw
  have hm := mem_interior_iff_mem_nhds.mp hw
  have hc := (hu.contDiffAt (mem_interior_iff_mem_nhds.mp (maps_interior h hw))).differentiableAt
    one_ne_zero
  have hd := (h.smooth_graph.contDiffAt hm).differentiableAt (by simp)
  rw [diff_columns (hc.comp w hd),fderiv_comp w hc hd,Function.comp_apply,
    show (8:ℝ) = 2*4 by norm_num,mul_assoc]
  refine columns_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.comp_apply,dy_eq hw]
  refine ((fderiv ℝ U _).le_opNorm _).trans ?_
  rw [mul_comm (4:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((DY b f w).le_of_opNorm_le
    (h.op_bound w (interior_subset hw)) _) (norm_nonneg _)

end Curvature.Initial.FirstOrder
