import Curvature.Initial.ForcedStrip.FirstTheta.Riccati.Variation
import Curvature.Initial.ForcedStrip.FirstTheta.Riccati.Hessian
import Curvature.Initial.ForcedStrip.FirstTheta.Slots.Basic

/-!
# Tangential slots of the differentiated Riccati equation

Lemma 49.23 (`st:initial-angular:first-T`). The estimate uses the
actual first angular variation of the second form, with both slots
still ambient. The constants require only the stated lower lapse
bound and unit lengths of the base tangent inputs.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open VectorTrace (covTwo)
open VectorTrace.Elliptic (leaf_length)
open Low (vectorSize)
open Norms (magnitude)
open Continuity (length)

namespace Riccati

private theorem collect {z m b s c v A B q p t W D R G H : ℝ}
    (hv : 0 ≤ v) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (ht : 0 ≤ t) (hw : 0 ≤ W)
    (hd : 0 ≤ D) (hr : 0 ≤ R) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (he : z + m + b + s + c = 0)
    (hm : |m| ≤ 3 * W * D)
    (hb' : |b| ≤ 4 * v * A + 2 * (B + G*W + G*W + (W*H*p + q*t)))
    (hs : |s| ≤ 2*p*t) (hc : |c| ≤ 8*W*R) :
    |z| ≤ 16 * (B + v*A + (q + p)*t + W * (D + R + G + H*p)) := by
  rw [show z = -(m + b + s + c) by linarith only [he],abs_neg]
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hm hb')) hs)) hc).trans ?_)
  rw [← sub_nonneg]
  ring_nf
  positivity

end Riccati

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient} (hx : x ∈ F.inside w)
    (ha : 1/2 ≤ F.a g w x)

local notation "T" => F.T₁ w g d
local notation "e" => F.leafFrame g w x
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
include H hx ha

theorem unit_tangent_le {X Y : Ambient} (hX : F.du w x X = 0) (hY : F.du w x Y = 0)
    (hu : length (g x) X = 1) (hz : length (g x) Y = 1) :
    |covTwo (F.tensorN g w T x) X Y| ≤ 16 * tangentCost F g w d x := by
  unfold tangentCost
  refine Riccati.collect (abs_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (abs_nonneg _) (Norms.length_nonneg _ _) (Norms.length_nonneg _ _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Riccati.first_identity H d hx hX hY)
    (Riccati.normalError_le H d hx hu hz) (Riccati.weighted_le H d hx hX hY hu hz ha)
    (Riccati.square_le H d hx hu hz) (Riccati.curvatureVariation_le H d hx hu hz)

theorem tangent_le (i j : Fin 2) :
    |covTwo (F.tensorN g w T x) (e i) (e j)| ≤ 16 * tangentCost F g w d x :=
  unit_tangent_le H d hx ha (F.frame_du w g H.inverse hx.1 i)
    (F.frame_du w g H.inverse hx.1 j) (leaf_length H hx.1 i) (leaf_length H hx.1 j)

end Curvature.Initial.ForcedStrip.FirstTheta
