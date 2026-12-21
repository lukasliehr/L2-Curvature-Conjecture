import Curvature.Parabolic.Composition.Derivative.Field
import Curvature.Parabolic.Composition.Derivative.Segment

/-!
# The Sobolev derivative of the substitution map

In `sc:parabolic:composition`, smoothness follows inductively from
smoothness of the rows of the derivative. The evaluation identities
are pointwise finite-dimensional derivative tests. Joint continuity
of the original map is a consequence of this criterion.
-/

open Set Filter MeasureTheory Metric
open scoped Real ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Composition.Derivative
open Sobolev (Domain Hs)
open Sobolev.Product (H4 four_gt contraction contraction_apply contraction_le C244)
local notation "rep" => Hs.realRepresentative

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

theorem successor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → H4 ℝ} {D : E → E →L[ℝ] H4 ℝ}
    {k : ℕ} (ho : IsOpen U) (hc : ContDiffOn ℝ k D U)
    (hd : ∀ w ∈ U, ∀ x : X, HasFDerivAt (fun u => rep (f u) x) ((eval x).comp (D w)) w) :
    ContDiffOn ℝ (k+1 : ℕ) f U := by
  have hh (z) (hz : z ∈ U) := hasFDerivAt ho hc.continuousOn hd hz
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨fun z hz => (hh z hz).differentiableAt.differentiableWithinAt,by simp,
    hc.congr fun z hz => (hh z hz).fderiv⟩

end Curvature.Parabolic.Composition.Derivative
