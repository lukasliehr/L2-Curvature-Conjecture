import Curvature.Sequence.IntrinsicCover.Charts
import Curvature.Sequence.IntrinsicCover.Bounds

/-!
# Controlled cover from the intrinsic low norms

Lemma `st:a2-initial-jets:cover`. The two cover constants are
universal. The upper endpoint for the radius depends only on the
given bounds B and v. The two formulations use the same endpoint,
including when B vanishes.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Sequence.IntrinsicCover

open Harmonic.Buffered (nabla)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u w z

variable {B v r : ℝ}

theorem cover (hB : 0 ≤ B) (hv : 0 < v) (D : MaximalData.{u})
    (hvol : ENNReal.ofReal v ≤ volumeRadius D.metric 1)
    (hlow : D.P 0 ≤ ENNReal.ofReal B) (hr : r ∈ Ioc (0:ℝ) (r₀ B hv)) :
    ∃ Z : Set D.M, ControlledCover.{u,w,z,u} D.metric r S N (fun p : Z => p.val) :=
  of_charts D.complete ⟨hr.1, hr.2.trans (radius hB hv).2⟩ (chart hB hv D hvol hlow hr)

theorem cover_completed (hB : 0 ≤ B) (hv : 0 < v) (D : MaximalData.{u})
    (hvol : ENNReal.ofReal v ≤ volumeRadius D.metric 1)
    (hlow : D.metric.tensorLp b₀ 2 univ (D.metric.ricciJetTensor 0) +
      D.metric.tensorLp b₀ 2 univ (nabla D.metric D.k) ≤ ENNReal.ofReal B)
    (hr : r ∈ Ioc (0:ℝ) (r₀ B hv)) :
    ∃ Z : Set D.M, ControlledCover.{u,w,z,u} D.metric r S N (fun p : Z => p.val) :=
  cover hB hv D hvol ((completed_low D).symm.trans_le hlow) hr

end Curvature.Sequence.IntrinsicCover
