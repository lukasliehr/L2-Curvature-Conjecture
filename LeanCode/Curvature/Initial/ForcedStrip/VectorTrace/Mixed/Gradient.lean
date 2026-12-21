import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Norm
import Curvature.Initial.ForcedStrip.VectorTrace.Slices

/-!
# Mixed fourth norm for the scalar projected gradients

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). At order
two the gradient estimate lands at order one. Lowering this to one
half before using the leaf embedding costs no constant. The sum is
over the three scalar remainders.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open RicciCoordinates (form field)
open Continuity (frame times box length)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH)
open Low (symbolLength vectorSize)
open Sobolev (sum_coord_axis axis)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

open LapseMultipliers (vector vector_length)
open Norms (components componentsH)

namespace Mixed

variable (H : Datum τ CL ε g k F) {φ : Ambient → ℝ}
include H

theorem gradient_four (hφ : Regular (F.S w) φ) (hs : s ∈ times 2) :
    leafLp F g w s 4 (vectorSize g (F.dP g w φ)) ≤
      ENNReal.ofReal CL ^ 2 * leafH F w s 2 φ := by
  by_cases hf : leafH F w s 2 φ = ⊤
  · have hc := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)
    rw [hf,ENNReal.mul_top (pow_ne_zero _ hc.ne')]
    exact le_top
  let A := vector ∘ F.dP g w φ
  have ha : Regular (F.S w) A := (regular_dP H hφ).post vector.contDiff
  have hu : Leaf.SmoothRow F w s (Leaf.ofReal (components A)) := by
    intro i
    exact Leaf.smooth_of_regular ((ha.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).post
      Complex.ofRealCLM.contDiff) s
  have he := H.calculus.leaf.norms.smooth F g w s hs τ.vector hu
  have hl : componentsH F w s (1/2) (components A) ≤ ENNReal.ofReal CL * leafH F w s 2 φ := by
    refine le_trans ?_ (gradient_row H hφ hs (by norm_num : (2:ℝ) ∈ Icc (-1/2:ℝ) 2)
      (lt_top_iff_ne_top.mpr hf))
    exact Finset.sum_le_sum fun i _ =>
      Norms.lower_le (by norm_num : (1:ℝ)/2 ≤ 2-1) _
  have hh := he.fourth (hl.trans_lt (by finiteness))
  rw [Leaf.lpRow_ofReal,Leaf.hRow_ofReal] at hh
  rw [show vectorSize g (F.dP g w φ) = magnitude g A from
    funext fun x => (vector_length (H.ambient.data.positive x) _).symm,sq,mul_assoc]
  exact hh.trans (mul_le_mul_right hl _)

theorem mixed_gradient (hφ : Regular (F.S w) φ) :
    mixedLp F g w 2 4 (vectorSize g (F.dP g w φ)) ≤
      ENNReal.ofReal CL ^ 2 * mixedH F w 2 2 φ :=
  Norms.time_le 2 _ (leaf_measurable H
    (LapseMultipliers.size_continuous H (regular_dP H hφ).smooth.continuousOn)
    (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num))
    (Measurable.scalar_ae hφ 2) (fun _ hs => gradient_four H hφ hs)

def rows (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient) :=
  ∑ i, vectorSize g (F.dP g w (coordinate V i))

omit H in
theorem rows_nonneg (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient) (x : Ambient) :
    0 ≤ rows F g w V x := by
  rw [rows,Finset.sum_apply]
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem rows_continuous (hV : Regular (F.S w) V) :
    ContinuousOn (rows F g w V) (F.S w) := by
  unfold rows
  rw [show (∑ i, vectorSize g (F.dP g w (coordinate V i))) =
      fun x => ∑ i, vectorSize g (F.dP g w (coordinate V i)) x from
    funext fun _ => Finset.sum_apply ..]
  exact continuousOn_finsetSum _ fun i _ => LapseMultipliers.size_continuous H
    (regular_dP H (regular_component hV i)).smooth.continuousOn

theorem rows_bound (hV : Regular (F.S w) V) (c : Ambient) :
    mixedLp F g w 2 4 (rows F g w V) ≤ ENNReal.ofReal CL ^ 2 * M F w V c := by
  refine (sum H (u := fun i => vectorSize g (F.dP g w (coordinate V i)))
    (fun i => LapseMultipliers.size_continuous H
      (regular_dP H (regular_component hV i)).smooth.continuousOn)).trans ?_
  refine le_trans ?_ (mul_le_mul_right (show Norms.horizontal F w 2 2
    (coordinate (V - fun _ => c)) ≤ M F w V c from le_self_add) _)
  rw [Norms.horizontal,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← dP_sub_const F g w V c i]
  exact mixed_gradient H (regular_component (regular_remainder hV c) i)

end Mixed
end Curvature.Initial.ForcedStrip.VectorTrace
