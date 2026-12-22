import Curvature.Optical.Massive.Sobolev.Endpoints
import Curvature.Optical.Massive.Sobolev.Input
import Curvature.Optical.Massive.Sobolev.Bridge
import Curvature.Optical.Massive.Lists.Maps

/-!
# Interpolation for the two component maps

The pivot inclusion is the first projection of the closed
subbundle graph. At order one inclusion into the ambient sum is
isometric, while its orthogonal projection is contractive.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive
open Sharp.Frame (Leaf)
open scoped Sharp.Frame.Leaf
open Sobolev (L2Class Hs)
open Sharp.Euclidean (realSize)
open Sums (factor)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 190000

variable {ι : Type*} [Fintype ι] {K s : ℝ} {p q : ι → ℕ} {L : Leaf K}

namespace Projection
variable (R : Projection L p q)

def size (s : ℝ) (x : R.Pivot) := Sums.fixedLevel (Q := R.onGraph) (P := R.Pivot) R.iota R.iota_injective s x

theorem forward_one (u : R.Domain) :
    ∃ v : Hs.realSpace 1 2 (Ambient p q),
      Hs.realPhysical zero_le_one v = R.forward (R.iota u) ∧ ‖v‖ ≤ endpoint K p q * ‖u‖ :=
  full_forward L u.val

theorem back_one (v : Hs.realSpace 1 2 (Ambient p q)) :
    ∃ u : R.Domain, R.iota u = R.back (Hs.realPhysical zero_le_one v) ∧
      ‖u‖ ≤ endpoint K p q * ‖v‖ := by
  have h := full_reverse L v
  exact ⟨R.restrictGraph h.choose,(R.iota_restrict h.choose).trans
    (congrArg R.restrictPivot h.choose_spec.1),(R.restrictGraph_bound h.choose).trans
      h.choose_spec.2⟩

theorem forward_size (hs : s ∈ Icc (0:ℝ) 1) (x : R.Pivot) :
    realSize s (R.forward x) ≤ ENNReal.ofReal (bound K p q s) * R.size s x :=
  Sums.fixed_forward (Q := R.onGraph) (P := R.Pivot) R.iota R.iota_injective R.forward (zero_lt_one.trans_le endpoint_ge)
    R.forward_bound R.forward_one hs x

theorem back_size (hs : s ∈ Icc (0:ℝ) 1) (v : Physical p q) :
    R.size s (R.back v) ≤ ENNReal.ofReal (bound K p q s) * realSize s v :=
  Sums.fixed_back (Q := R.onGraph) (P := R.Pivot) R.iota R.iota_injective R.back (zero_lt_one.trans_le endpoint_ge)
    R.back_bound R.back_one hs v

end Projection
end Curvature.Optical.Massive
