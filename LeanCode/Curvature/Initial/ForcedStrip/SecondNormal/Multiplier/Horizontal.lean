import Curvature.Initial.ForcedStrip.FirstNormal.Gradient
import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Vector
import Curvature.Initial.ForcedStrip.Forcing.Estimates

/-!
# Horizontal suprema of the second normal variation

In `st:initial-angular:Z-bounds`, the leaf norm of a continuous
scalar is lower semicontinuous in time. Approach both boundary
leaves through the full-measure set in the essential bound.
Subtract the constant vector only in the horizontal norms.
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

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
local notation "Z" => F.Z w g d
local notation "Y" => F.Z₂ w g d
local notation "L" => ENNReal.ofReal CL
local notation "K" => ENNReal.ofReal (cost CL)
local notation "δ" => ENNReal.ofReal ε

theorem timeSup_le_of_lower {f : ℝ → ℝ≥0∞}
    (hu : LowerSemicontinuous (fun t : times 2 => f t))
    (hf : AEMeasurable f timeMeasure) : timeSup f ≤ timeLp ⊤ f := by
  rw [timeLp,if_pos hf,eLpNorm_exponent_top]
  let A := eLpNormEssSup f timeMeasure
  have h : ∀ᵐ s ∂timeMeasure, f s ≤ A := by
    filter_upwards [enorm_ae_le_eLpNormEssSup f timeMeasure] with t ht
    rw [enorm_eq_self] at ht
    exact ht
  have hc : IsClosed {t : times 2 | f t ≤ A} := hu.isClosed_preimage A
  refine iSup₂_le fun s hs => ?_
  obtain ⟨t,ht,hl⟩ := FirstNormal.good_times h hs
  let z : ℕ → times 2 := fun n => ⟨t n,(ht n).1⟩
  have he : Tendsto z atTop (𝓝 ⟨s,hs⟩) := tendsto_subtype_rng.mpr hl
  have hv : ∀ᶠ n in atTop, z n ∈ {r : times 2 | f r ≤ A} := .of_forall fun n => (ht n).2
  have ht' := hc.mem_of_tendsto he hv
  exact ht'

theorem trace_bound {u : Ambient → ℝ} (hu : Regular (F.S w) u) (b : ℝ) :
    timeSup (fun s => leafH F w s b u) ≤ mixedH F w ⊤ b u :=
  timeSup_le_of_lower (f := fun s => leafH F w s b u)
    (Measurable.scalar hu.smooth.continuousOn b) (Measurable.scalar_ae hu b)

theorem remainder (F : Phase) (g : Field) (d : Direction w) :
    F.Z w g d - (fun _ => -w.val) = F.secondRemainder w g d := by
  funext x
  rw [Pi.sub_apply,sub_neg_eq_add,Phase.secondRemainder]

theorem unit (w : Sphere) : ‖-w.val‖ₑ = 1 := by
  rw [enorm_neg,← ofReal_norm,norm_eq_of_mem_sphere,ENNReal.ofReal_one]

include H

theorem graph_bound : M F w Z (-w.val) ≤ Y := by
  have hz := H.inverse.regular_Z H.ambient d
  rw [M,remainder,Phase.Z₂,Phase.secondNormalSize]
  refine add_le_add (le_add_self) (Finset.sum_le_sum fun i _ => trace_bound ?_ _)
  rw [← remainder]
  exact VectorTrace.regular_component (VectorTrace.regular_remainder hz _) _

theorem coordinate_bound (i : Fin 3) {x : Ambient} (hx : x ∈ F.S w) :
    ‖Z x i‖ₑ ≤ K * (1+Y) := by
  have he := VectorTrace.value_bound H (H.inverse.regular_Z H.ambient d) (-w.val) i hx
  rw [unit] at he
  exact he.trans (mul_le_mul_right (add_le_add_right (graph_bound H d) _) _)

theorem euclidean {x : Ambient} (hx : x ∈ F.S w) : ‖Z x‖ₑ ≤ 3 * K * (1+Y) := by
  conv_lhs => rw [← Sobolev.sum_coord_axis (Z x)]
  refine (enorm_sum_le ..).trans ?_
  have he (i : Fin 3) : ‖Z x i • Sobolev.axis i‖ₑ = ‖Z x i‖ₑ := by
    rw [← ofReal_norm,norm_smul,Sobolev.norm_axis,mul_one,ofReal_norm]
  simp_rw [he]
  refine (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => coordinate_bound H d i hx).trans_eq ?_
  simp [mul_assoc]

theorem value : stripSup F w (vectorSize g Z) ≤ 6 * K * (1+Y) := by
  refine iSup₂_le fun x hx => ?_
  rw [← ofReal_norm,Real.norm_of_nonneg (show 0 ≤ vectorSize g Z x from Real.sqrt_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (VectorTrace.Elliptic.length_le_norm H.ambient x (Z x))).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ofReal_norm,ENNReal.ofReal_ofNat]
  exact (mul_le_mul_right (euclidean H d hx) 2).trans_eq (by ring)

end Multiplier
end Curvature.Initial.ForcedStrip.SecondNormal
