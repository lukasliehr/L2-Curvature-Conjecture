import Curvature.Optical.CutTrace.Signal

/-!
# Bulk Gaussian curvature from the scalar flux

First take the unweighted L² norm of the quadratic Gauss term on
every leaf. The time interval has length at most one. Change to the
area density on the slab only after this step.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (SlabField)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t B : ℝ} (H : Hodge.Setting s E M) {P : Planar.Geometry K s}

local notation "W" => ClosedData.cylinder 0 s X

theorem weightedGauss_smooth : ContDiffOn ℝ ∞ (weightedGauss H) W := by
  let J := Time.Domain.closedInterval H.d.lt
  have hh (i : Pair) := SectionCurl.Commutator.smooth_spatial («J» := J) (rotation_smooth H i)
  refine (((hh 0).clm_apply (contDiffOn_const (c := Sobolev.axis 1))).sub
    ((hh 1).clm_apply (contDiffOn_const (c := Sobolev.axis 0)))).congr ?_
  exact fun z hz => weightedGauss_eq H hz.1 z.2

theorem gauss_smooth : ContDiffOn ℝ ∞ (gauss H) W := by
  refine ((H.J_smooth.inv fun _ hz => (H.J_pos hz).ne').mul
    (weightedGauss_smooth H)).congr ?_
  intro z hz
  exact (inv_mul_cancel_left₀ (H.J_pos hz).ne' _).symm

theorem slab_measurable {F : Base → ℝ} (hf : ContinuousOn F W) :
    AEStronglyMeasurable F (slab s) := by
  rw [Sharp.slab_closed]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem slab_two {F : Base → ℝ} (hs : s ≤ 1) (hf : ContinuousOn F W)
    (hb : ∀ t ∈ Icc 0 s, eLpNorm (fun x => F (t,x)) 2 volume ≤ ENNReal.ofReal B) :
    eLpNorm F 2 (slab s) ≤ ENNReal.ofReal B := by
  rw [← Sharp.tx_two (slab_measurable hf),Sharp.tx]
  refine (eLpNorm_mono_enorm_ae (g := fun _ => ENNReal.ofReal B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [enorm_eq_self,enorm_eq_self]
    exact hb t ht
  · rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,enorm_eq_self,Sharp.time_mass]
    exact mul_le_of_le_one_right' (ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr hs)
      (by positivity))

def bulkCost (K : ℝ) := √K * (4*(leafCost K)^2) + K

namespace Assumptions

variable {H} (h : Assumptions H P η)
include h

theorem area_two (F : Base → ℝ) :
    eLpNorm F 2 (areaSlab H) ≤ ENNReal.ofReal (√K) * eLpNorm F 2 (slab s) := by
  have hj : ∀ᵐ z ∂slab s, K⁻¹ ≤ H.J z ∧ H.J z ≤ K := by
    rw [Sharp.slab_closed]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
    have hc : H.J z = (P.P z.1).ρ z.2 := congrFun (h.J_eq hz.1) z.2
    rw [hc]
    exact P.density z.1 z.2
  simpa only [areaSlab,Sharp.Frame.densityMeasure,ENNReal.toReal_ofNat,Real.sqrt_eq_rpow] using
    (Sharp.Frame.norm_bounds h.pos hj F 2).1

variable (r : Rows H)
include r

theorem incoming_smooth (i j : Pair) : ContDiffOn ℝ ∞ (second H H.χBar i j) W := by
  refine (((h.second_smooth (chi_smooth H) i j).neg).sub
    ((contDiffOn_const (c := (2:ℝ))).mul (h.second_smooth (kP_smooth H) i j))).congr ?_
  exact fun z hz => r.incoming _ hz.1 _ _ _

theorem quadratic_smooth : ContDiffOn ℝ ∞ (quadratic H) W := by
  have hc := h.second_smooth (chi_smooth H)
  have hc' := h.incoming_smooth r
  exact ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (hc i j).mul (hc' i j)).sub ((ContDiffOn.sum fun i _ => hc i i).mul
      (ContDiffOn.sum fun i _ => hc' i i))).div_const _

theorem rho_continuous : ContinuousOn H.ρ W :=
  ((gauss_smooth H).continuousOn.neg.add (h.quadratic_smooth r).continuousOn).congr
    fun z hz => r.gauss z.1 hz.1 z.2

theorem gauss_bulk :
    eLpNorm (gauss H) 2 (areaSlab H) ≤ ENNReal.ofReal (bulkCost K * η) := by
  let Q := 4 * (leafCost K)^2
  have hη := h.eta.1
  have hk := h.pos
  have hq : eLpNorm (quadratic H) 2 (slab s) ≤ ENNReal.ofReal (Q * η) := by
    refine slab_two H.time.2 (h.quadratic_smooth r).continuousOn fun t ht => ?_
    exact (h.leaf r ht).quadratic_bound.norm.trans (ENNReal.ofReal_le_ofReal
      (by unfold Q; linarith only [h.square_bound]))
  have hQ : eLpNorm (quadratic H) 2 (areaSlab H) ≤ ENNReal.ofReal (√K * (Q*η)) :=
    (h.area_two _).trans ((mul_le_mul_right hq _).trans_eq
      (ENNReal.ofReal_mul (Real.sqrt_nonneg K)).symm)
  have hr : eLpNorm H.ρ 2 (areaSlab H) ≤ ENNReal.ofReal (K*η) := le_add_self.trans h.main
  have ha : areaSlab H ≪ slab s := withDensity_absolutelyContinuous _ _
  have he : gauss H =ᵐ[areaSlab H] quadratic H - H.ρ := by
    apply ha.ae_le
    rw [Sharp.slab_closed]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
    rw [Pi.sub_apply,r.gauss z.1 hz.1 z.2]
    ring
  rw [eLpNorm_congr_ae he]
  refine (eLpNorm_sub_le ((slab_measurable (h.quadratic_smooth r).continuousOn).mono_ac ha)
    ((slab_measurable (h.rho_continuous r)).mono_ac ha) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      ((add_le_add hQ hr).trans_eq ?_)
  have hq' : 0 ≤ Q := by unfold Q; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),bulkCost,add_mul,mul_assoc (√K) (4*(leafCost K)^2) η]

end Assumptions
end Curvature.Optical.CutTrace
