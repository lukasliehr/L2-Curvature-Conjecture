import Curvature.Sharp.Frame.RealIso
import Curvature.Interpolation.Lower

/-!
# Geometric endpoints and the fractional norm

The real fixed graph of the frame connection represents the
order-one completion. Transfer just its value projection to
the list pivot. The gradient space keeps its two covariant
components in the same metric as the heat form.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

open Curvature.Interpolation (Pair inclusion)

abbrev Space (L : Leaf K M) (r : ℕ) := (L.bundle r).realV L.P
abbrev Covectors (L : Leaf K M) (r : ℕ) := (L.bundle r).realG L.P

@[reducible] scoped instance spaceGroup (r : ℕ) : NormedAddCommGroup (L.Space r) :=
  Submodule.normedAddCommGroup ((L.bundle r).realForm L.P).form.fixed

@[reducible] scoped instance spaceInner (r : ℕ) : InnerProductSpace ℝ (L.Space r) :=
  inferInstanceAs (InnerProductSpace ℝ ((L.bundle r).realForm L.P).form.fixed)

scoped instance spaceComplete (r : ℕ) : CompleteSpace (L.Space r) :=
  inferInstanceAs (CompleteSpace ((L.bundle r).realForm L.P).form.fixed)

@[reducible] scoped instance covectorGroup (r : ℕ) : NormedAddCommGroup (L.Covectors r) :=
  Submodule.normedAddCommGroup ((L.bundle r).covectorConj L.P).fixed

@[reducible] scoped instance covectorInner (r : ℕ) : InnerProductSpace ℝ (L.Covectors r) :=
  inferInstanceAs (InnerProductSpace ℝ ((L.bundle r).covectorConj L.P).fixed)

def include₁ (r : ℕ) : L.Space r →L[ℝ] L.Pivot r :=
  (L.realIso r).symm.toLinearIsometry.toContinuousLinearMap.comp ((L.bundle r).realForm L.P).iota

def gradient₁ (r : ℕ) : L.Space r →L[ℝ] L.Covectors r :=
  (L.bundle r).realGradient L.P

theorem include₁_apply (r : ℕ) (u : L.Space r) :
    L.realIso r (L.include₁ r u) = ((L.bundle r).realForm L.P).iota u :=
  (L.realIso r).apply_symm_apply _

theorem include₁_value (u : L.Space r) :
    L.complexClass (L.include₁ r u) = ((L.bundle r).testGraph L.P).iota u.val :=
  congrArg Subtype.val (L.include₁_apply r u)

theorem include₁_injective (r : ℕ) : Function.Injective (L.include₁ r) :=
  (L.realIso r).symm.injective.comp ((L.bundle r).realForm L.P).iota_injective

theorem include₁_dense (r : ℕ) : DenseRange (L.include₁ r) :=
  (L.realIso r).symm.surjective.denseRange.comp
    ((L.bundle r).realForm L.P).iota_dense (L.realIso r).symm.continuous

theorem include₁_norm (r : ℕ) (u : L.Space r) :
    ‖L.include₁ r u‖ = ‖((L.bundle r).testGraph L.P).iota u.val‖ :=
  (L.realIso r).symm.norm_map _

theorem include₁_bound (r : ℕ) (u : L.Space r) : ‖L.include₁ r u‖ ≤ ‖u‖ :=
  (L.include₁_norm r u).trans_le (((L.bundle r).testGraph L.P).norm_iota_le u.val)

theorem graph_norm (u : L.Space r) :
    ‖u‖ ^ 2 = ‖L.include₁ r u‖ ^ 2 + ‖L.gradient₁ r u‖ ^ 2 := by
  rw [L.include₁_norm]
  exact ((L.bundle r).testGraph L.P).norm_sq u.val

def pair (r : ℕ) : Pair ℝ (L.Pivot r) (L.Pivot r) (L.Space r) :=
  inclusion (L.include₁ r).toLinearMap (L.include₁_injective r)

theorem pair_left (u : L.Pivot r) : (L.pair r).left u = u := rfl
theorem pair_right (u : L.Space r) : (L.pair r).right u = L.include₁ r u := rfl

end Leaf
end Curvature.Sharp.Frame
