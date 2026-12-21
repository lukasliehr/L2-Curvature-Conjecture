import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
import Curvature.Initial.ForcedStrip.VectorTrace.Errors
import Curvature.Initial.ForcedStrip.VectorTrace.Plane

/-!
# The common majorant for the three second derivatives

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
Only the planar trace requires a small multiple of the ordered
second partials. The other two estimates can use their full sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open Norms (magnitude)
open Low (vectorSize)

variable (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (T : Ambient → AmbientTensor 0 2) (B : Ambient → AmbientTensor 1 1) (c : Ambient)

def majorant (x : Ambient) :=
  vectorSize g (F.dP g w (trace g T)) x +
  F.tensorPLength g w (normalForm F g w T) x +
  magnitude g (F.thetaArray g w) x * magnitude g T x + 16000000 * errorSize F g w V T B x

def ordered (z : Label) := ∑ i, ∑ j, ‖R F w V c z.1 i j z.2‖

def diagonal (z : Label) := ∑ i, R F w V c z.1 i i z.2

theorem ordered_nonneg (z : Label) : 0 ≤ ordered F w V c z := by
  unfold ordered
  positivity

theorem majorant_nonneg (x : Ambient) : 0 ≤ majorant F g w V T B x := by
  unfold majorant errorSize Low.symbolLength vectorSize Continuity.length
    magnitude Norms.length Phase.tensorPLength
  positivity

private theorem four_terms {f : Fin 2 → Fin 2 → ℝ} {a : ℝ}
    (h : ∀ i j, f i j ≤ 4000000 * a) : ∑ i, ∑ j, f i j ≤ 16000000 * a := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j).trans_eq ?_
  simp
  ring

variable {F g w V T B c} {τ : Types} {CL ε : ℝ} {k : Field}
    (H : Datum τ CL ε g k F) (hsmall : CL * ε ≤ 1/2) (h : Fields F g w V T B c ε)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

include H hsmall h

theorem diagonal_le (z : Label) (hz : z ∈ box 2) :
    ‖diagonal F w V c z‖ ≤ 4096 *
      (majorant F g w V T B (F.X w z) + CL * ε * ordered F w V c z) := by
  obtain ⟨s,y⟩ := z
  have hs : s ∈ times 2 := hz.1
  refine (Elliptic.planar_trace_le H h.tensor h.symmetric hsmall hs y
    (fun i j => R F w V c s i j y) (fun i j => h.R_symmetric hs i j y)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (four_terms (fun i j => (R_errors H hsmall h hs i j y).1)))
    le_rfl) (by norm_num)

theorem tensor_approx (z : Label) (hz : z ∈ box 2) :
    F.tensorPLength g w T (F.X w z) ≤
      32 * (majorant F g w V T B (F.X w z) + ordered F w V c z) := by
  obtain ⟨s,y⟩ := z
  have hs : s ∈ times 2 := hz.1
  refine (Elliptic.tensorP_le H h.tensor hs y (fun i j => R F w V c s i j y)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [majorant,add_right_comm _ (16000000 * _)]
  exact add_le_add (add_le_add (add_le_add (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    le_rfl) le_rfl) (four_terms fun i j => (R_errors H hsmall h hs i j y).1)

theorem vector_approx (z : Label) (hz : z ∈ box 2) :
    F.vectorPPLength g w V (F.X w z) ≤
      32 * (majorant F g w V T B (F.X w z) + ordered F w V c z) := by
  obtain ⟨s,y⟩ := z
  have hs : s ∈ times 2 := hz.1
  refine (Elliptic.vectorPP_le H h.regular hs y (fun i j => R F w V c s i j y)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [add_comm (majorant ..)]
  refine add_le_add le_rfl ((four_terms fun i j => (R_errors H hsmall h hs i j y).2).trans ?_)
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Norms.length_nonneg _ _) (Norms.length_nonneg _ _)))

end Curvature.Initial.ForcedStrip.VectorTrace
