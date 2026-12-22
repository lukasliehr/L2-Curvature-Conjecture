import Curvature.Initial.ForcedStrip.Forcing.Weak.Lapse
import Curvature.Initial.ForcedStrip.Forcing.First.Closed
import Curvature.Initial.ForcedStrip.Forcing.Calculus
import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Low

/-!
# Raising a slot before estimating the weak angular products

Lemma 49.16 (`st:initial-angular:r-forcing`). Use the contraction
in (P3)(iv) which inserts N in k and raises the remaining covector
index. Both operations take place in the same fixed metric.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times frame frame_resolution)
open Norms (leafH componentsH components timeMeasure)
open RicciCoordinates (form Mat form_symm)
open FirstNormal.Half (sizeV multV normal_multiplier vector_multiplier vector_inner first_finite
  shapePlan twoSlots)
open LapseMultipliers (vectorIndex)
open VectorTrace (covTwo sharp sharp_pair covTwoL covTwo_axis)
open Sobolev (sum_coord_axis axis)
open Low (kArray)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Leaf.Layout

theorem sharp_coords {G : Mat 3} (hp : G.PosDef) (A : AmbientTensor 0 2) (u : Ambient)
    (i : Fin 3) : sharp G A u i = ∑ j, G⁻¹ j i * ∑ l, u l * A (Fin.elim0,![l,j]) := by
  let L : Ambient →L[ℝ] ℝ := EuclideanSpace.proj i
  have he := congrArg L (frame_resolution hp (sharp G A u))
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  refine he.symm.trans ?_
  simp_rw [form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian) _ (sharp G A u)]
  rw [frame_product hp]
  simp only [sharp_pair hp]
  have hw (j) : covTwo A u (axis j) = ∑ l, u l * A (Fin.elim0,![l,j]) := by
    conv_lhs => rw [← sum_coord_axis u]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,covTwo_axis]
  simp only [hw]
  simp [L,axis,mul_ite]

theorem raise_plan {G : Mat 3} (hp : G.PosDef) (A : AmbientTensor 0 2) (u : Ambient)
    (i : Slot 1 0) :
    shapePlan.product G (fun j => (LapseMultipliers.vector u j : ℂ))
      (fun j => (A j : ℂ)) i = (LapseMultipliers.vector (sharp G A u) i : ℂ) := by
  change _ = (sharp G A u (i.1 0) : ℂ)
  rw [Plan.product,← twoSlots.sum_comp,Fintype.sum_prod_type,sharp_coords hp]
  simp only [Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Plan.matrix,← vectorIndex.symm.sum_comp]
  simp [Plan.weight,shapePlan,variance,indices,link,Leaf.Layout.read,Leaf.Layout.vector,
    vectorIndex,LapseMultipliers.vector,twoSlots,Fin.prod_univ_two,apply_ite Complex.ofReal,ite_mul]
  ring

end Weak

def raisedK (F : Phase) (g k : Field) (w : Sphere) (x : Ambient) :=
  sharp (g x) (kArray k x) (F.N g w x)

def kNW (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  form (k x) (F.N g w x) (F.W w g d x)

namespace Weak

variable {F : Phase} {w : Sphere} {τ : Types} {CL ε s : ℝ} {g k : Field}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "C" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "W" => F.W w g d

def raisedCost (CL : ℝ) := ENNReal.ofReal CL * 2 * ENNReal.ofReal CL
def pairedCost (CL : ℝ) := ENNReal.ofReal CL * ENNReal.ofReal (FirstNormal.multiplierCost CL) *
  raisedCost CL

include H

theorem raised_regular (w : Sphere) : Regular (F.S w) (raisedK F g k w) :=
  ((H.ambient.joint_inverse F).restrict w).apply
    (((FirstNormal.Bulk.regular_k H w).post covTwoL.contDiff).apply
      ((H.inverse.joint_N H.ambient).restrict w))

theorem kNW_eq (x : Ambient) :
    kNW F g k w d x = form (g x) (W x) (raisedK F g k w x) := by
  rw [form_symm (H.ambient.data.metric_symm x),raisedK,sharp_pair (H.ambient.data.positive x)]
  rfl

theorem kNW_regular : Regular (F.S w) (kNW F g k w d) := by
  rw [funext (kNW_eq H d)]
  exact (((H.ambient.joint_form F).restrict w).apply (H.inverse.regular_W H.ambient d)).apply
    (raised_regular H w)

include hsmall

theorem raised_half (w : Sphere) (hs : s ∈ times 2) :
    sizeV F w s (raisedK F g k w) ≤ raisedCost CL * δ := by
  have hk : componentsH F w s (1/2) (components (kArray k)) ≤ ENNReal.ofReal (CL * ε) :=
    le_self_add.trans ((le_iSup₂_of_le s hs le_rfl).trans (le_add_self.trans (H.low.second w)))
  have hn := normal_multiplier H w hsmall
  rw [← FirstNormal.Half.vector_row]
  refine (vector_multiplier H hs τ.covariant τ.vector shapePlan
    ((H.inverse.joint_N H.ambient).restrict w) (hn.trans_lt (by norm_num))
    (FirstNormal.Bulk.regular_k H w) (hk.trans_lt ENNReal.ofReal_lt_top) _
    (fun x _ => raise_plan (H.ambient.data.positive x) _ _)).trans ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)] at hk
  exact (mul_le_mul' (mul_le_mul_right hn _) hk).trans_eq (mul_assoc _ _ _).symm

theorem paired_half (hs : s ∈ times 2) :
    leafH F w s (1/2) (kNW F g k w d) ≤ pairedCost CL * B := by
  have hm := FirstNormal.multiplier_le H hsmall d
  have hf := hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (first_finite H d))
  have hk := (raised_half H hsmall w hs).trans
    (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit))
  rw [funext (kNW_eq H d)]
  refine (vector_inner H hs (H.inverse.regular_W H.ambient d) hf (raised_regular H w)
    (hk.trans_lt (by unfold raisedCost; finiteness))).trans ?_
  exact (mul_le_mul' (mul_le_mul_right hm _) hk).trans_eq (by unfold pairedCost; ring)

end Weak
end Curvature.Initial.ForcedStrip.Forcing
