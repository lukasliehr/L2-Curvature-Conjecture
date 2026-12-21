import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Continuity

/-!
# Tangential Riccati estimates on the closed strip

For Lemma 49.23 (`st:initial-angular:first-T`) the two test vectors
come from the orthonormalized graph columns. These vectors and the
normal derivative in the Cartesian array both extend continuously
to each cap.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


include H in
theorem close_tangent
    (ht : ∀ z ∈ F.inside w, ∀ i j, |covTwo (F.tensorN g w T z) (L z i) (L z j)| ≤
      16 * tangentCost F g w d z)
    (hx : x ∈ F.S w) (i j : Fin 2) :
    |covTwo (F.tensorN g w T x) (L x i) (L x j)| ≤ 16 * tangentCost F g w d x := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hs := smooth_tensorD_along H (H.inverse.regular_T₁ H.ambient d) hn.smooth
  have hc : ContinuousOn (fun z => |covTwo (F.tensorN g w T z) (L z i) (L z j)|) (F.S w) :=
    (((covTwoL.contDiff.comp_contDiffOn hs).clm_apply
      (smooth_leafFrame H w i)).clm_apply (smooth_leafFrame H w j)).continuousOn.abs
  have hb : ContinuousOn (fun z => 16 * tangentCost F g w d z) (F.S w) :=
    continuousOn_const.mul (tangentCost_continuous H d)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (F.inside_dense w hx)
  have hi : F.inside w ⊆ F.S w := fun _ hz => hz.1
  exact le_of_tendsto_of_tendsto ((hc x hx).mono hi) ((hb x hx).mono hi)
    (eventually_mem_nhdsWithin.mono fun z hz => ht z hz i j)

end Curvature.Initial.ForcedStrip.FirstTheta
