import Curvature.Initial.ForcedStrip.SecondNormal.Multiplier.Horizontal

/-!
# Scalar derivative rows and the connection correction

For `st:initial-angular:Z-bounds`, the scalar derivatives of the
remainder cost the horizontal size alone. The connection acts on
all of Z, so its estimate must retain the small data factor.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH horizontal)
open Phase (coordinate)
open Low (vectorSize symbolLength)
open VectorTrace (M cost)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Multiplier
open VectorTrace.Mixed (rows correction correction_continuous)
open VectorTrace (gradient_two dP_sub_const regular_component regular_remainder regular_dP)
open Forcing (MixedEstimate)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
local notation "Z" => F.Z w g d
local notation "Y" => F.Z₂ w g d
local notation "L" => ENNReal.ofReal CL
local notation "K" => ENNReal.ofReal (cost CL)
local notation "δ" => ENNReal.ofReal ε

include H

theorem symbol_bound {s : ℝ} (hs : s ∈ times 2) (w : Sphere) :
    leafLp F g w s 2 (symbolLength g) + leafLp F g w s 4 (symbolLength g) ≤
      ENNReal.ofReal (CL*ε) :=
  (le_iSup₂_of_le s hs le_rfl).trans (le_add_self.trans (H.low.connection w))

theorem correction_leaf {s : ℝ} (hs : s ∈ times 2) {q : ℝ≥0∞}
    (hg : leafLp F g w s q (symbolLength g) ≤ ENNReal.ofReal (CL*ε)) :
    leafLp F g w s q (correction g Z) ≤ 3*K*L*(Y+δ) := by
  have hc : Continuous (F.pullScalar w (symbolLength g) s) :=
    (VectorTrace.Bulk.symbols_continuous H).comp (F.chart w hs).1.continuous
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hc.aestronglyMeasurable
    (c := 3 * K * (1+Y)) ?_) ((mul_le_mul_right hg _).trans ?_)
  · refine .of_forall fun y => ?_
    rw [Phase.pullScalar,correction,enorm_mul,enorm_norm,mul_comm]
    exact mul_le_mul_left (euclidean H d (F.mem w ⟨hs,trivial⟩)) _
  · rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    have he : δ * (1+Y) ≤ Y + δ := by
      rw [mul_add,mul_one,add_comm]
      exact add_le_add_left (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)) _
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_right he (3*K*L))

theorem correction_mixed :
    MixedEstimate F g w 4 (correction g Z) (6*K*L*(Y+δ)) := by
  have hh : timeSup (fun s => leafLp F g w s 4 (correction g Z)) ≤ 3*K*L*(Y+δ) :=
    iSup₂_le fun _ hs => correction_leaf H d hs (le_add_self.trans (symbol_bound H hs w))
  exact (MixedEstimate.of_leaf H
    (correction_continuous H (H.inverse.regular_Z H.ambient d)) hh).enlarge (le_of_eq (by ring))

theorem rows_mixed : MixedEstimate F g w 4 (rows F g w Z) (L^2 * Y) :=
  ⟨VectorTrace.Mixed.rows_continuous H (H.inverse.regular_Z H.ambient d),
    (VectorTrace.Mixed.rows_bound H (H.inverse.regular_Z H.ambient d) (-w.val)).trans
      (mul_le_mul_right (graph_bound H d) _)⟩

include hsmall

theorem scalar_row_bound {s : ℝ} (hs : s ∈ times 2) (i : Fin 3) :
    leafLp F g w s 2 (vectorSize g (F.dP g w (coordinate Z i))) ≤ 12 * L * Y := by
  let f := coordinate (Z - fun _ => -w.val) i
  have hc : Regular (F.S w) f :=
    regular_component (regular_remainder (H.inverse.regular_Z H.ambient d) _) i
  have ht : leafH F w s 1 f ≤ Y :=
    (FirstNormal.slice_mono F w f s (by norm_num : (1:ℝ) ≤ 5/4)).trans
      ((VectorTrace.slice_le F w Z (-w.val) i hs).trans (graph_bound H d))
  rw [← dP_sub_const F g w Z (-w.val) i]
  exact (FirstNormal.gradient_leaf H hsmall hc hs).trans (mul_le_mul_right ht _)

theorem rows_leaf {s : ℝ} (hs : s ∈ times 2) :
    leafLp F g w s 2 (rows F g w Z) ≤ 36 * L * Y := by
  let U := fun i => vectorSize g (F.dP g w (coordinate Z i))
  have hi (i) : ContinuousOn (U i) (F.S w) :=
    FirstNormal.gradient_continuous H (regular_component (H.inverse.regular_Z H.ambient d) i)
  have he : F.pullScalar w (rows F g w Z) s = ∑ i, F.pullScalar w (U i) s := by
    funext y
    simp only [Phase.pullScalar,rows,Finset.sum_apply,U]
  rw [leafLp,he]
  refine (eLpNorm_sum_le (s := Finset.univ)
    (fun i _ => VectorTrace.Bulk.pull_measurable (hi i) hs) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    scalar_row_bound H hsmall d hs i).trans_eq (by simp; ring)

end Multiplier
end Curvature.Initial.ForcedStrip.SecondNormal
