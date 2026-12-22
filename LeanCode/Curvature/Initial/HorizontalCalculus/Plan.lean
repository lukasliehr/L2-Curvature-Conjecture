import Curvature.Initial.HorizontalCalculus.Weights
import Curvature.Initial.HorizontalCalculus.Rows
import Curvature.Initial.HorizontalCalculus.Chart

/-!
# Multiplication for an arbitrary contraction plan

Part (P3)(iv) in `st:fd062-2:products`. Keep the coefficient
fixed while extending the second factor. Each output row uses its
own metric links and all Cartesian components of the coefficient.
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

open ForcedStrip.Leaf (SmoothRow pull coefficient MultiplierMap ComplexField)
open ForcedStrip.Leaf.Layout (Plan)
open ForcedStrip.Norms (count)

def planCost (C L : ℝ) (r t u v a b : ℕ) :=
  count a b * (count r t * (C ^ (r+t+(u+v)+(a+b)) * (fractionalCost * L)))

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)
variable {r t u v a b : ℕ} {L ρ : ℝ} {m : ComplexField r t}
    (hm : SmoothRow F w s m) (hf : coefficient g F w s m < ⊤)
    (hL : 0 ≤ L)
    (he : ∀ i, eLpNorm (pull F w s (m i)) ⊤ volume +
      eLpNorm (classicalGradient (pull F w s (m i))) 2 volume ≤
      ENNReal.ofReal L * coefficient g F w s m) (hb : |ρ| ≤ 1/2)

include h hm hf hL he hb

theorem entry (i : Slot r t) :
    Mult (pull F w s (m i)) ρ (fractionalCost * (L * (coefficient g F w s m).toReal)) := by
  have hc := smooth_pull h (hm i)
  have ht := (he i).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  obtain ⟨hl,hd⟩ := ENNReal.add_lt_top.mp ht
  have hu : MemLp (pull F w s (m i)) ⊤ volume :=
    ⟨hc.continuous.aestronglyMeasurable,hl⟩
  have hv : MemLp (classicalGradient (pull F w s (m i))) 2 volume :=
    ⟨(Sobolev.classicalGradient_continuous (hc.of_le (by simp))).aestronglyMeasurable,hd⟩
  have hc' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) (he i)
  rw [ENNReal.toReal_add hl.ne hd.ne,toReal_eLpNorm hu.1,toReal_eLpNorm hv.1,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hL] at hc'
  exact (fractional hc hu hv hb).enlarge (mul_le_mul_of_nonneg_left hc'
    (zero_le_one.trans fractional_one))

theorem plan_row (D : Plan r t u v a b) (k : Slot a b) (j : Slot u v) :
    Mult (D.row g F w s m k j) ρ
      (count r t * (C ^ (r+t+(u+v)+(a+b)) *
        (fractionalCost * (L * (coefficient g F w s m).toReal)))) := by
  let z (i : Slot r t) (y : Plane) :=
    (D.weight (g (F.X w (s,y))) i j k : ℂ) * pull F w s (m i) y
  let M := C ^ (r+t+(u+v)+(a+b)) * (fractionalCost * (L * (coefficient g F w s m).toReal))
  have hz (i) : Mult (z i) ρ M :=
    (plan_weight h (hb.trans (by norm_num)) D i j k).mul (entry h hm hf hL he hb i)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
    Mult.sum Finset.univ (m := z) (k := fun _ => M) hz

theorem plan_map (D : Plan r t u v a b) {CL : ℝ} (hC : planCost C L r t u v a b ≤ CL) :
    Nonempty (MultiplierMap CL g F w s ρ m D) := by
  have hh := plan_row h hm hf hL he hb D
  refine ⟨Rows.matrix hh,fun Z => ?_,fun Z k => Rows.acts (hh k) Z,
    fun hz k => Rows.smooth (hh k) hz⟩
  refine (Rows.matrix_bound hh Z).trans (mul_le_mul_left ?_ _)
  conv_rhs => rw [← ENNReal.ofReal_toReal hf.ne,← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (le_of_eq (by unfold planCost count; ring))
    (mul_le_mul_of_nonneg_right hC ENNReal.toReal_nonneg)

end Curvature.Initial.HorizontalCalculus
