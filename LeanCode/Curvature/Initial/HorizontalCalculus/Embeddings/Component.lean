import Curvature.Initial.HorizontalCalculus.Embeddings.Scalar
import Curvature.Initial.HorizontalTensor.Length

/-!
# Single components and the tensor length

Use the graph density in the Lebesgue norms and planar measure
in each Cartesian Fourier class. The upper bound can be taken
on a single maximizing component of each finite array.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Norms (leafLp count)
open ForcedStrip.Leaf (lpRow hRow hSize ComplexField tensorSize pull MeasurableRow)
open HorizontalTensor (component_le tensorSize_le)

namespace Component

def length (r t : ℕ) := 4 * ForcedStrip.Norms.cost r t
def total (r t : ℕ) := 8 * ForcedStrip.Norms.cost r t * count r t

theorem length_pos (r t : ℕ) : 0 < length r t :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (HorizontalTensor.lengthCost_one ..))

theorem total_pos (r t : ℕ) : 0 < total r t :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (HorizontalTensor.lengthCost_one ..)))
    (zero_lt_one.trans_le (HorizontalTensor.count_one ..))

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)
variable {r t : ℕ} {p : ℝ≥0∞} (u : ComplexField r t)

theorem h_le (F : Phase) (w : Sphere) (s b : ℝ) (i : Slot r t) :
    size b (pull F w s (u i)) ≤ hRow F w s b u :=
  Finset.single_le_sum (f := fun j => hSize F w s b (u j)) (fun _ _ => zero_le) (Finset.mem_univ i)

include h

theorem le (hp : 1 ≤ p) (i : Slot r t) :
    eLpNorm (pull F w s (u i)) p volume ≤ ENNReal.ofReal (length r t) * lpRow F g w s p u := by
  refine (to_volume h hp _).trans ?_
  have he : eLpNorm (pull F w s (u i)) p (F.chartArea g w s) ≤
      ENNReal.ofReal (ForcedStrip.Norms.cost r t) * lpRow F g w s p u := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) _
    exact (component_le h _ u i).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (ForcedStrip.Norms.cost_nonneg ..))
  rw [length,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,mul_assoc]
  exact mul_le_mul_right he _

theorem upper (hu : MeasurableRow F w s u) (hp : 1 ≤ p) :
    ∃ i : Slot r t, lpRow F g w s p u ≤
      ENNReal.ofReal (total r t) * eLpNorm (pull F w s (u i)) p volume := by
  let L (i : Slot r t) := eLpNorm (pull F w s (u i)) p volume
  let v (i : Slot r t) := fun y => ‖pull F w s (u i) y‖
  let m := fun y => tensorSize g u (F.X w (s,y))
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image L Finset.univ_nonempty
  have hc := ForcedStrip.Norms.cost_nonneg r t
  have he : eLpNorm m p volume ≤ ENNReal.ofReal (2*ForcedStrip.Norms.cost r t) *
      eLpNorm (∑ j, v j) p volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) _
    rw [Finset.sum_apply,Real.norm_of_nonneg (show 0 ≤ m y from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact tensorSize_le h _ u
  have hs : eLpNorm (∑ j, v j) p volume ≤ ENNReal.ofReal (count r t) * L i := by
    refine (eLpNorm_sum_le (f := v) (fun j _ => (hu j).norm) hp).trans ?_
    have hh : ∑ j, eLpNorm (v j) p volume ≤ ∑ _j : Slot r t, L i :=
      Finset.sum_le_sum fun j hj => by simpa only [v,eLpNorm_norm,L] using hi j hj
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,ENNReal.ofReal_natCast]
      using hh
  refine ⟨i,(to_area h hp m).trans ((mul_le_mul_right (he.trans (mul_le_mul_right hs _)) _).trans_eq ?_)⟩
  rw [total,ENNReal.ofReal_mul (by positivity : 0 ≤ 8*ForcedStrip.Norms.cost r t),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  unfold L
  ring

end Component

end Curvature.Initial.HorizontalCalculus
