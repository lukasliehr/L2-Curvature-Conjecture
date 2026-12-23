import Curvature.Optical.Bootstrap.Frame.Scalar

/-!
# Heat operators independent of the recorded leaf constant

For `st:fd096-3:frame`. The heat operator of a framed plane uses only the
metric and the frame. The comparison constant and the bound on the
connection enter the leaf structure as proofs.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp.Frame (Leaf)
open Heat (Profiles Symbol)
open Heat.Parameter (Lists)
open Bootstrap

open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000

variable {K M : ℝ} {a b : ℝ≥0∞} {r : ℕ}

theorem same_op (L : Leaf K a) (R : Leaf M b) (hg : L.P.g = R.P.g) (he : L.e = R.e)
    (g : Symbol) (v : Lists r) : Heat.Parameter.op L r g v = Heat.Parameter.op R r g v := by
  rcases L with ⟨⟨_,g,_,_,_⟩,e,_,_,_⟩
  rcases R with ⟨⟨_,g',_,_,_⟩,e',_,_,_⟩
  change g = g' at hg
  change e = e' at he
  subst g' e'
  rfl

theorem same_dy (p : Profiles) (L : Leaf K a) (R : Leaf M b) (hg : L.P.g = R.P.g)
    (he : L.e = R.e) (v : Lists r) : Blocks.dy p L v = Blocks.dy p R v :=
  tsum_congr fun _ => congrArg _ (same_op L R hg he _ v)

end Curvature.Optical.InitialCap
