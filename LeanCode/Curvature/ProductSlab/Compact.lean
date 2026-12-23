import Curvature.ProductSlab.Lengths
import Curvature.ProductSlab.Restrict

/-!
# Uniform bounds for compactly supported fields on a cut

For `st:fd156-1:cap-balance`. A continuous field on `J × ℝ³` that vanishes outside a cylinder
`J × {‖x‖ ≤ R}` has uniformly bounded slice norms and finite volume norms, because the density of
the slices is bounded on the compact cylinder. Integrals over the slices are continuous in time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test differentialSupport)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ}

/-- The cylinder `J × {‖x‖ ≤ R}`. -/
def cylinder (W : Window S) (R : ℝ) : Set (W.J × Space) := {q | ‖q.2‖ ≤ R}

theorem cylinder_compact (W : Window S) (R : ℝ) : IsCompact (cylinder W R) := by
  have h : cylinder W R = (univ : Set W.J) ×ˢ Metric.closedBall (0:Space) R := by
    ext q
    simp [cylinder]
  rw [h]
  exact (isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp isCompact_Icc)).prod
    (isCompact_closedBall _ _)

/-- A compact set is contained in a cylinder. -/
theorem exists_cylinder {W : Window S} {K : Set (W.J × Space)} (hK : IsCompact K) :
    ∃ R, K ⊆ cylinder W R := by
  obtain ⟨R,hR⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
  exact ⟨R,fun q hq => hR _ ⟨q,hq,rfl⟩⟩

namespace Framed

variable (D : Framed S) (W : Window S) {V : Type*} [NormedAddCommGroup V] {F : W.J × Space → V}
    {R : ℝ}

/-- The balls have uniformly bounded volume on the slices. -/
theorem ball_bound (R : ℝ) : ∃ N : ℝ≥0∞, N ≠ ⊤ ∧
    ∀ r : W.J, D.μ (D.time W r) (Metric.closedBall 0 R) ≤ N := by
  obtain ⟨M,hM⟩ := (cylinder_compact W R).exists_bound_of_continuousOn
    (D.density_continuous W).continuousOn
  refine ⟨ENNReal.ofReal M * volume (Metric.closedBall (0:Space) R),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne,fun r => ?_⟩
  rw [D.μ_eq W r,withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
    ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
  exact (le_abs_self _).trans (hM (r,x) (mem_closedBall_zero_iff.mp hx))

instance vol_finite_compacts : IsFiniteMeasureOnCompacts (D.vol W) := by
  rw [D.vol_eq W]
  have : IsLocallyFiniteMeasure ((W.dt.prod volume).withDensity
      fun q => ENNReal.ofReal (D.n W q * D.density W q)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal ((D.n_continuous W).mul (D.density_continuous W))
  infer_instance

variable (hF : Continuous F) (hz : ∀ q, q ∉ cylinder W R → F q = 0)
include hF hz

theorem exists_height : ∃ M : ℝ, ∀ q, ‖F q‖ ≤ ‖(cylinder W R).indicator (fun _ => M) q‖ := by
  obtain ⟨M,hM⟩ := (cylinder_compact W R).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨M,fun q => ?_⟩
  by_cases hq : q ∈ cylinder W R
  · rw [indicator_of_mem hq]
    exact (hM q hq).trans (le_abs_self _)
  · rw [hz q hq,indicator_of_notMem hq,norm_zero,norm_zero]

/-- The slice norms of a field supported in a cylinder are uniformly bounded. -/
theorem slice_norm_bound (p : ℝ≥0∞) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r, D.norm W p F r ≤ C := by
  obtain ⟨M,hM⟩ := exists_height W hF hz
  obtain ⟨N,hN,hb⟩ := D.ball_bound W R
  refine ⟨‖M‖ₑ * N ^ (1 / p.toReal),ENNReal.mul_ne_top enorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hN),fun r => ?_⟩
  have h : D.norm W p F r ≤ eLpNorm ((Metric.closedBall (0:Space) R).indicator fun _ => M) p
      (D.μ (D.time W r)) := by
    refine eLpNorm_mono fun x => (hM (r,x)).trans_eq (congrArg (fun a : ℝ => ‖a‖) ?_)
    by_cases hx : ‖x‖ ≤ R
    · rw [indicator_of_mem (show (r,x) ∈ cylinder W R from hx),
        indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]
    · rw [indicator_of_notMem (show (r,x) ∉ cylinder W R from hx),
        indicator_of_notMem fun h => hx (mem_closedBall_zero_iff.mp h)]
  refine h.trans ((eLpNorm_indicator_const_le _ _).trans (mul_le_mul_right ?_ _))
  exact ENNReal.rpow_le_rpow (hb r) (by positivity)

theorem iSup_norm_finite (p : ℝ≥0∞) : (⨆ r, D.norm W p F r) < ⊤ := by
  obtain ⟨C,hC,hb⟩ := D.slice_norm_bound W hF hz p
  exact (iSup_le hb).trans_lt hC.lt_top

/-- The volume norms of a field supported in a cylinder are finite. -/
theorem total_finite (p : ℝ≥0∞) : D.total W p F < ⊤ := by
  obtain ⟨M,hM⟩ := exists_height W hF hz
  refine ((eLpNorm_mono hM).trans (eLpNorm_indicator_const_le _ _)).trans_lt ?_
  exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (cylinder_compact W R).measure_lt_top.ne)

omit hF in
theorem total_integrable [NormedSpace ℝ V] (hF : Continuous F) : Integrable F (D.vol W) :=
  hF.integrable_of_hasCompactSupport ((cylinder_compact W R).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun q hq => by_contra fun h => hq (hz q h))
      (cylinder_compact W R).isClosed))

theorem slice_integrable [NormedSpace ℝ V] (r : W.J) :
    Integrable (fun x => F (r,x)) (D.μ (D.time W r)) := by
  obtain ⟨C,hC,hb⟩ := D.slice_norm_bound W hF hz 1
  refine memLp_one_iff_integrable.mp ⟨?_,(hb r).trans_lt hC.lt_top⟩
  exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

omit [NormedAddCommGroup V] hF hz in
/-- The slice integrals of a continuous function supported in a cylinder are continuous. -/
theorem slice_integral_continuous {F : W.J × Space → ℝ} (hF : Continuous F)
    (hz : ∀ q, q ∉ cylinder W R → F q = 0) :
    Continuous fun r => ∫ x, F (r,x) ∂D.μ (D.time W r) := by
  have he (r : W.J) : ∫ x, F (r,x) ∂D.μ (D.time W r) =
      ∫ x in Metric.closedBall (0:Space) R, D.density W (r,x) * F (r,x) := by
    have hm : Measurable fun x => D.density W (r,x) :=
      ((D.density_continuous W).comp (continuous_const.prodMk continuous_id)).measurable
    rw [D.μ_eq W r,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    · refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (D.density_pos W _).le,smul_eq_mul]
    · rw [hz (r,x) fun h => hx (mem_closedBall_zero_iff.mpr h),mul_zero]
  rw [funext he]
  have : CompactSpace W.J := isCompact_iff_compactSpace.mp isCompact_Icc
  exact continuous_parametric_integral_of_continuous
    (((D.density_continuous W).mul hF : Continuous _)) (isCompact_closedBall _ _)

end Framed
end Curvature.ProductSlab
