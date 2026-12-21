import Curvature.Regional.Estimate.Curl

/-!
# Absolute bounds in extended norms

For `st:global-maximal:regional-estimate`, use the regional energy
to bound the error term, and add its absolute integral to the curl
estimate. No finiteness of the two regional quantities is needed
until conversion to the real inequality.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration
open Extension.Classical (Choices Setup ReferenceData)
variable {terminal : Bool} {R : UnitSlab terminal} {D : Set R.M} {W : Field R 4}

theorem residual_bound (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D)
    (hW : ∀ p ∈ D, Weyl R p (W p)) :
    eLpNorm (remainder R W) 1 (R.dV.restrict D) ≤
      ENNReal.ofReal pressureConstant * (energy R W D ^ 2 * R.remainder) := by
  refine le_trans ?_ (mul_le_mul_right (weighted_bound hw hd) _)
  rw [eLpNorm_one_eq_lintegral_enorm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hd fun p hp => ?_
  have hi := ENNReal.ofReal_le_ofReal (remainder_bound R W p (hW p hp))
  rw [← Real.enorm_eq_ofReal_abs] at hi
  refine hi.trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg pressureConstant_nonneg (sq_nonneg _)),
    ENNReal.ofReal_mul pressureConstant_nonneg,ENNReal.ofReal_pow (length_nonneg _ _ _),
    Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (length_nonneg _ _ _),abs_of_nonneg (show 0 ≤ errorLength R p from
      Real.sqrt_nonneg _),mul_assoc]

theorem contraction_split (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D) :
    eLpNorm (contraction R W) 1 (R.dV.restrict D) ≤
      eLpNorm (remainder R W) 1 (R.dV.restrict D) +
      eLpNorm (fun p => ∑ a, ∑ i, term R W a i p) 1 (R.dV.restrict D) := by
  let f := fun p => ∑ a, ∑ i, term R W a i p
  have hc : ContinuousOn f D :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun i _ => continuous_term hw a i
  have he : contraction R W = -(remainder R W + f) := funext (decompose R W)
  rw [he,eLpNorm_neg]
  exact eLpNorm_add_le ((continuous_remainder hw).aestronglyMeasurable hd)
    (hc.aestronglyMeasurable hd) le_rfl

variable {c : Choices} {s : Setup c} {d : ReferenceData s} {C η : ℝ}
    (Z : ReferenceSlab d terminal C η) {D : Set Z.R.M} {W : Field Z.R 4}

theorem total_bound (hw : ContinuousFieldOn Z.R W D) (hd : IsCompact D)
    (hW : ∀ p ∈ D, Weyl Z.R p (W p)) :
    eLpNorm (contraction Z.R W) 1 (Z.R.dV.restrict D) ≤
      ENNReal.ofReal pressureConstant * (energy Z.R W D ^ 2 * ENNReal.ofReal (C * η^2)) +
      curlCost C (bulk Z.R W D) (flux Z.phases W D) * ENNReal.ofReal (C * η) :=
  (contraction_split hw hd.measurableSet).trans (add_le_add
    ((residual_bound hw hd.measurableSet hW).trans
      (mul_le_mul_right (mul_le_mul_right Z.bounds.remainder _) _))
    (curl_bound Z hw hd hW))

end Curvature.Regional
