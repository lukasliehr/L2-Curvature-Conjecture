import Curvature.Initial.ForcedStrip.VectorTrace.Time.Horizontal
import Curvature.Initial.ForcedStrip.VectorTrace.Time.Trace
import Curvature.Initial.ForcedStrip.VectorTrace.Slices

/-!
# Scalar normal derivatives of the vector components

For `st:initial-angular:vector-trace-prop`, the subtracted Cartesian
constant disappears from the ordinary derivative. The connection
instead multiplies the full field. The geometric trace estimate
puts its entries in the half-order space on every leaf.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Time
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (leafH leafLp size componentsH)
open LapseMultipliers (coefficientField scalar_coefficient)
open Phase (coordinate)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (h : Datum T CL ε g k F) {V : Ambient → Ambient} (hV : Regular (F.S w) V)
    (c : Ambient) {s : ℝ}
set_option maxHeartbeats 480000

def productCost (CL : ℝ) := CL * (2 * cost CL) * (CL * (21792 * CL))

theorem productCost_nonneg (hCL : 1 ≤ CL) : 0 ≤ productCost CL := by
  have hc := zero_lt_one.trans_le hCL
  unfold productCost cost
  positivity

include h hV

theorem coordinate_eq (i : Fin 3) {x : Ambient} (hx : x ∈ F.S w) :
    F.nScalar g w (coordinate (V - fun _ => c) i) x =
      coordinate (F.vectorN g w V) i x -
        ∑ j, coordinate V j x * entry F g w i j x := by
  let L : Ambient →L[ℝ] ℝ := EuclideanSpace.proj i
  have hv := hV.smooth.differentiableOn (by simp) _ hx
  have hd := (L.hasFDerivAt.comp_hasFDerivWithinAt x hv.hasFDerivWithinAt).fderivWithin
    (F.unique w x hx)
  rw [F.nScalar_eq h.ambient.data.positive]
  change fderivWithin ℝ (fun z => (L ∘ V) z - c i) (F.S w) x (F.N g w x) = _
  rw [fderivWithin_sub_const,hd,coordinate,Phase.vectorN,Phase.vectorD,PiLp.add_apply,
    on_axes]
  simp only [coordinate,entry,add_sub_cancel_right]
  rfl

theorem coefficient (hsmall : CL*ε ≤ 1/2) (hs : s ∈ times 2) (j : Fin 3) :
    Leaf.coefficient g F w s (coefficientField (coordinate V j)) ≤
      2 * (ENNReal.ofReal (cost CL) * (‖c‖ₑ + M F w V c)) := by
  rw [scalar_coefficient h w hs (regular_component hV j),two_mul]
  refine add_le_add ?_ (gradient_bound h hsmall hV c j hs)
  rw [leafLp,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun y => ?_)
  rw [Phase.pullScalar,← ofReal_norm,Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs,ofReal_norm]
  exact value_bound h hV c j (F.mem w ⟨hs,trivial⟩)

theorem product_bound (hsmall : CL*ε ≤ 1/2) (hm : M F w V c < ⊤)
    (hs : s ∈ times 2) (i j : Fin 3) :
    leafH F w s (1/2) (fun x => coordinate V j x * entry F g w i j x) ≤
      ENNReal.ofReal (productCost CL) * (ENNReal.ofReal ε * (‖c‖ₑ + M F w V c)) := by
  have hc := coefficient h hV c hsmall hs j
  have he := entry_trace h w hsmall i j hs
  refine (product h hs (regular_component hV j) (entry_regular h w i j)
    (hc.trans_lt (by finiteness)) (he.trans_lt (by finiteness))).trans ?_
  refine (mul_le_mul' (mul_le_mul_right hc _) he).trans_eq ?_
  have hCL : 0 < CL := zero_lt_one.trans_le h.ambient.constant
  have hk : 0 ≤ cost CL := by unfold cost; positivity
  rw [productCost,ENNReal.ofReal_mul (show 0 ≤ CL * (2 * cost CL) by positivity)]
  simp only [ENNReal.ofReal_mul hCL.le,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 21792),ENNReal.ofReal_ofNat]
  ring

theorem normal_slice (hsmall : CL*ε ≤ 1/2) (hm : M F w V c < ⊤)
    (hs : s ∈ times 2) (i : Fin 3) :
    leafH F w s (1/2) (F.nScalar g w (coordinate (V - fun _ => c) i)) ≤
      componentsH F w s (1/2) (coordinate (F.vectorN g w V)) +
      3 * (ENNReal.ofReal (productCost CL) * (ENNReal.ofReal ε * (‖c‖ₑ + M F w V c))) := by
  let z := fun y => (F.pullScalar w (coordinate (F.vectorN g w V) i) s y : ℂ)
  let t := fun j y => (F.pullScalar w (fun x => coordinate V j x * entry F g w i j x) s y : ℂ)
  have he : (fun y => (F.pullScalar w (F.nScalar g w (coordinate (V - fun _ => c) i)) s y : ℂ))
      = fun y => z y - ∑ j, t j y := by
    funext y
    rw [Phase.pullScalar,coordinate_eq h hV c i (F.mem w ⟨hs,trivial⟩),
      Complex.ofReal_sub,Complex.ofReal_sum]
    rfl
  rw [leafH,he]
  refine (size_sub _ _).trans (add_le_add ?_ ((size_sum t).trans ?_))
  · exact Finset.single_le_sum (f := fun j => leafH F w s (1/2) (coordinate (F.vectorN g w V) j))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  · refine (Finset.sum_le_sum (s := Finset.univ)
      fun j _ => product_bound h hV c hsmall hm hs i j).trans_eq ?_
    simp

end Curvature.Initial.ForcedStrip.VectorTrace.Time
