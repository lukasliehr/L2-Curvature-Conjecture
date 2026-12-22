import Curvature.Optical.ParallelFrame.RaySup.Two
import Curvature.Optical.Estimates.Planar

/-!
# The planar estimate applied to the cube

For `st:fm096-1:ray-sup` the integrated cubic L² norm is bounded
by the square of the maximal L⁴ norm times the L² spatial derivative.
Both extrema in time include the initial and terminal values.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt tx)

variable {s : ℝ} {f a : Field}

theorem slice_smooth (hf : ContDiffOn ℝ 1 f (strip s)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    ContDiff ℝ 1 (fun x => f (t,x)) :=
  contDiffOn_univ.mp (hf.comp (f := fun x => (t,x))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩))

theorem square_slice (hs : 0 < s) (hf : ContinuousOn f (strip s)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    eLpNorm (fun x => f (t,x)^2) 2 volume ≤ xt s 4 ⊤ f ^ 2 := by
  apply (ENNReal.pow_le_pow_left_iff (two_ne_zero : (2:ℕ) ≠ 0)).mp
  rw [sq_norm,xt_eq hs hf,← pow_mul,show 2*2 = (4:ℕ) by norm_num,fourth_norm]
  refine lintegral_mono fun x => ?_
  rw [enorm_eq_self,enorm_pow,← pow_mul,show 2*2 = (4:ℕ) by norm_num]
  exact pow_le_pow_left' (maximum_ge ht x f) _

theorem cube_slice (hs : 0 < s) (hf : ContDiffOn ℝ 1 f (strip s))
    {t : ℝ} (ht : t ∈ Icc 0 s) (hk : HasCompactSupport (fun x => f (t,x)))
    (ha : ContinuousOn a (strip s))
    (hb : ∀ x, ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ a (t,x)) :
    eLpNorm (fun x => f (t,x)^3) 2 volume ≤
      3 * xt s 4 ⊤ f^2 * eLpNorm (fun x => a (t,x)) 2 volume := by
  have hc := slice_smooth hf ht
  have hu : HasCompactSupport (fun x => f (t,x)^3) :=
    HasCompactSupport.of_support_subset_isCompact hk fun x hx =>
      subset_tsupport _ (fun he => hx (by simp [he]))
  refine (planar_one (hc.pow 3) hu).2.2.trans ?_
  have hi := product_one ((hc.continuous.pow 2).aestronglyMeasurable (μ := volume))
    (slice ha ht).aestronglyMeasurable 3
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at hi
  refine le_trans (b := eLpNorm (fun x => 3 * f (t,x)^2 * a (t,x)) 1 volume)
    (eLpNorm_mono_real ?_) ?_
  · intro x
    rw [((hc.differentiable one_ne_zero x).hasFDerivAt.pow 3).fderiv,norm_smul,
      nsmul_eq_mul,Nat.cast_ofNat,show 3-1=(2:ℕ) by norm_num,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb x) (by positivity)
  · exact hi.trans (mul_le_mul_left (mul_le_mul_right (square_slice hs hf.continuousOn ht) _) _)

theorem slice_two_measurable (ha : ContinuousOn a (strip s)) :
    AEStronglyMeasurable (fun t => eLpNorm (fun x => a (t,x)) 2 volume) (time s) := by
  have h := measurable ha
  exact (Sharp.measurable_tx h.stronglyMeasurable_mk 2).aestronglyMeasurable.congr
    ((Measure.ae_ae_eq_curry_of_prod h.ae_eq_mk.symm).mono fun _ ht => eLpNorm_congr_ae ht)

theorem cube (hs : 0 < s) (hf : ContDiffOn ℝ 1 f (strip s))
    (hk : ∀ t ∈ Icc 0 s, HasCompactSupport (fun x => f (t,x)))
    (ha : ContinuousOn a (strip s))
    (hb : ∀ t ∈ Icc 0 s, ∀ x, ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ a (t,x)) :
    eLpNorm (fun z => f z^3) 2 (slab s) ≤ 3 * xt s 4 ⊤ f^2 * eLpNorm a 2 (slab s) := by
  rw [← Sharp.tx_two (u := fun z => f z^3) (measurable (hf.continuousOn.pow 3)),← Sharp.tx_two (measurable ha)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ (slice_two_measurable ha) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [enorm_eq_self,enorm_eq_self]
  exact cube_slice hs hf ht (hk _ ht) ha (hb _ ht)

end Curvature.Optical.RaySup
