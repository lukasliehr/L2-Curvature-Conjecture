import Curvature.Regional.Estimate.Face
import Curvature.Regional.Estimate.Potential
import Curvature.Regional.Background

/-!
# The cost of the nine boost entries

For `st:global-maximal:regional-estimate`, the face test is uniform in
the label, angle and level, including zero flux. Each boost entry has
its own representation. Only their total budget is used after Hölder.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration
open Extension.Classical (Choices Setup ReferenceData)
local notation "A" => 𝓡∂ 4
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)

variable {terminal : Bool} {R : UnitSlab terminal} {D : Set R.M} {W : Field R 4}

theorem output_ae (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D)
    (a i : Spatial) : AEStronglyMeasurable (output R W a i) (R.dV.restrict D) := by
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  have hφ : SmoothScalar A (R.boost a i) := R.potential.smooth a 0 i.succ
  have hc : AEStronglyMeasurable (coeff R W a i k) (R.dV.restrict D) :=
    (aestronglyMeasurable_indicator_iff hd).mp
      (coeff_measurable hw hd a i k).aestronglyMeasurable
  exact (hφ.directional (R.C.smooth k)).mdifferentiable.continuous.aestronglyMeasurable.mul hc

theorem term_cost (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D)
    (hW : ∀ p ∈ D, Weyl R p (W p)) (a i : Spatial) :
    eLpNorm (term R W a i) 1 (R.dV.restrict D) ≤
      bulk R W D * eLpNorm (output R W a i) 2 (R.dV.restrict D) := by
  have h := (hw.norm.aestronglyMeasurable hd (μ := R.dV))
  have he : term R W a i =ᵐ[R.dV.restrict D] fun p => length R W p * output R W a i p :=
    (ae_restrict_mem hd).mono fun p hp => term_eq R W a i p (hW p hp)
  rw [eLpNorm_congr_ae he]
  exact Background.scalar_holder (p := 2) (q := 2) (r := 1) h (output_ae hw hd a i)

variable {c : Choices} {s : Setup c} {d : ReferenceData s} {C η : ℝ}
    (Z : ReferenceSlab d terminal C η) {D : Set Z.R.M} {W : Field Z.R 4}

def curlCost (C : ℝ) (M F : ℝ≥0∞) :=
  M * (ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√(√C)) * (ENNReal.ofReal (4*√5) * F))

theorem entry_cost (hw : ContinuousFieldOn Z.R W D) (hd : IsCompact D)
    (hW : ∀ p ∈ D, Weyl Z.R p (W p)) (a i : Spatial) :
    eLpNorm (term Z.R W a i) 1 (Z.R.dV.restrict D) ≤
      curlCost C (bulk Z.R W D) (flux Z.phases W D) * (Z.representation a i).coefficient.budget := by
  have he := atoms_scalar b₄ (Z.representation a i).represents hd (coeff Z.R W a i)
    (coeff_measurable hw hd.measurableSet a i) (coeff_bounded hw hd hW a i)
    (face_test (Z.representation a i).retains hw hd.measurableSet hW a i)
  refine (term_cost hw hd.measurableSet hW a i).trans ((mul_le_mul_right he _).trans_eq ?_)
  unfold curlCost
  ac_rfl

theorem curl_bound (hw : ContinuousFieldOn Z.R W D) (hd : IsCompact D)
    (hW : ∀ p ∈ D, Weyl Z.R p (W p)) :
    eLpNorm (fun p => ∑ a, ∑ i, term Z.R W a i p) 1 (Z.R.dV.restrict D) ≤
      curlCost C (bulk Z.R W D) (flux Z.phases W D) * ENNReal.ofReal (C * η) := by
  have ht (a i) := (continuous_term hw a i).aestronglyMeasurable
    (μ := Z.R.dV) hd.measurableSet
  have hs (a) : AEStronglyMeasurable (fun p => ∑ i, term Z.R W a i p)
      (Z.R.dV.restrict D) := Finset.aestronglyMeasurable_fun_sum _ (fun i _ => ht a i)
  refine le_trans ?_ (mul_le_mul_right Z.budget _)
  rw [Finset.mul_sum]
  exact (Background.finite_triangle (fun a _ => hs a) le_rfl).trans
    (Finset.sum_le_sum fun a _ => by
      rw [Finset.mul_sum]
      exact (Background.finite_triangle (fun i _ => ht a i) le_rfl).trans
        (Finset.sum_le_sum fun i _ => entry_cost Z hw hd hW a i))

end Curvature.Regional
