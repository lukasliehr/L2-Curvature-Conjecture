import Curvature.Parabolic.Principal.Symbol
import Curvature.Parabolic.Conventions.Product
import Curvature.Parabolic.Sobolev.Integer

/-!
# The principal coefficient estimate

Lemma 20.10 (`sc:parabolic:principal-product`). The leading term
first has coefficient one. We then enlarge both coefficients to
the common numerical constant used in the evolution estimates.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Sobolev.Product (uniform third contraction_bound)

def CA : ℝ := 64 * √(15 * integerCost 4 2) * CE

theorem CA_lower : 64 * CE ≤ CA := by
  have hh : 1 ≤ √(15 * integerCost 4 2) :=
    Real.one_le_sqrt.mpr (by linarith [integerCost_one 4 2])
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hh) CE_pos.le

theorem CA_one : 1 ≤ CA :=
  (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 64) CE_one).trans CA_lower

theorem CA_pos : 0 < CA := zero_lt_one.trans_le CA_one

theorem CA_embedding : 15 * Sobolev.Product.c 2 ≤ CA := by
  have he : CS ≤ CE := by
    refine le_trans ?_ (le_max_left (CEm 4) _)
    rw [CEm]
    exact le_mul_of_one_le_left CS_pos.le
      (by exact_mod_cast (show 1 ≤ (4:ℕ).choose 2 by decide))
  have hc : Sobolev.Product.c 2 ≤ CS := le_max_right _ _
  linarith [CA_lower,CE_one]

set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 150000

def principal : Hs.realSpace 4 2 Mat →L[ℝ] H 6 →L[ℝ] H 4 :=
  (matrixDot.flip.comp (D2Of (by norm_num : (4:ℝ)+2 ≤ 6))).flip

theorem principal_apply (a : Hs.realSpace 4 2 Mat) (v : H 6) :
    principal a v = matrixDot a (D2Of (by norm_num : (4:ℝ)+2 ≤ 6) v) := rfl

theorem principal_value (a : Hs.realSpace 4 2 Mat) (v : H 6) (x : Domain 2) :
    Hs.realRepresentative (principal a v) x = ∑ i, ∑ j,
      Hs.realRepresentative a x (i,j) *
        fderiv ℝ (fderiv ℝ (Hs.realRepresentative v)) x (axis i) (axis j) := by
  rw [principal_apply,matrixDot_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [D2Of_value (by norm_num),Real.inner_apply,mul_comm]

theorem principal_tame (a : Hs.realSpace 4 2 Mat) (v : H 6) :
    ‖principal a v‖ ≤ uniform a * ‖v‖ +
      15 * Sobolev.Product.c 2 * ‖a‖ * ‖realLower (by norm_num : (5:ℝ) ≤ 6) 2 ℝ v‖ := by
  let h : (4:ℝ)+2 ≤ 6 := by norm_num
  have ht : third (D2Of h v) ≤ ‖realLower (by norm_num : (5:ℝ) ≤ 6) 2 ℝ v‖ := by
    change ‖realLower (by norm_num : (3:ℝ) ≤ 4) 2 Mat (D2Of h v)‖ ≤ _
    rw [D2Of_lower (by norm_num : (3:ℝ) ≤ 4) (by norm_num : (5:ℝ) ≤ 6)
      h (by norm_num)]
    exact D2Of_bound _ _
  exact (contraction_bound a (D2Of h v)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (D2Of_bound h v) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg (by norm_num)
        (Sobolev.Product.c_nonneg 2)) (norm_nonneg _))))

theorem principal_product (a : Hs.realSpace 4 2 Mat) (v : H 6) :
    ‖principal a v‖ ≤ CA * (uniform a * ‖v‖ +
      ‖a‖ * ‖realLower (by norm_num : (5:ℝ) ≤ 6) 2 ℝ v‖) := by
  refine (principal_tame a v).trans ?_
  rw [mul_add,mul_assoc (15 * _)]
  exact add_le_add (le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) CA_one)
    (mul_le_mul_of_nonneg_right CA_embedding (by positivity))

theorem principal_bound {a : Hs.realSpace 4 2 Mat} {B : ℝ}
    (hB : ∀ x, ‖Hs.realRepresentative a x‖ ≤ B) (v : H 6) :
    ‖principal a v‖ ≤ CA * (B * ‖v‖ +
      ‖a‖ * ‖realLower (by norm_num : (5:ℝ) ≤ 6) 2 ℝ v‖) := by
  have hp : uniform a ≤ B := BoundedContinuousFunction.norm_le_of_nonempty.mpr hB
  exact (principal_product a v).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) le_rfl) CA_pos.le)


theorem principal_product_sup (a : Hs.realSpace 4 2 Mat) (v : H 6) :
    ‖principal a v‖ ≤ CA * ((⨆ y, ‖Hs.realRepresentative a y‖) * ‖v‖ +
      ‖a‖ * ‖realLower (by norm_num : (5:ℝ) ≤ 6) 2 ℝ v‖) := by
  have hh := principal_product a v
  rw [uniform,BoundedContinuousFunction.norm_eq_iSup_norm] at hh
  exact hh

end Curvature.Parabolic
