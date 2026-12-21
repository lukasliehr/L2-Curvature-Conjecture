import Curvature.Initial.Structure.Reduction
import Curvature.Initial.Structure.Commutator.Lapse

/-!
# The sign of the intrinsic divergence

Lemma 53.7 (`st:PI-regx:Na-equation`).
The prescribed one-form is the negative of the restriction\nof the source with its last slot fixed at the normal.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    (k : BilinearField 𝓘(ℝ,V) M)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
local notation "N" => normal g u
local notation "a" => lapse g u
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem derivative_neg {h : BilinearField I M} (hg : SmoothMetric I h)
    (Y : TangentField V M) (p : M) :
    hg.vectorDerivative (-Y) p = -hg.vectorDerivative Y p := by
  have he : vectorEntry I p (-Y) = -vectorEntry I p Y := by
    funext z
    exact map_neg _ _
  have hx := (extChartAt I p).map_source (mem_extChartAt_source p)
  ext w
  unfold SmoothMetric.vectorDerivative vectorDerivativeInChart
  simp only [he,fderivWithin_neg (uniqueDiffOn_extChartAt_target _ _ hx),
    Pi.neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
    map_neg,neg_apply]
  simp only [map_add,map_neg]
  abel

theorem div_H (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    D.divForm s (D.H k s) x = - D.divForm s (D.eta k s N) x := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  have he : (fun y => ((D.riemannian s).flat y).symm (D.H k s y)) =
      -(fun y => ((D.riemannian s).flat y).symm (D.eta k s N y)) := by
    funext y
    exact map_neg _ _
  unfold divForm
  rw [he]
  unfold div Coarea.divergence
  rw [derivative_neg]
  exact map_neg (LinearMap.trace ℝ _) _

end Curvature.Initial.LocalLevels.Data
