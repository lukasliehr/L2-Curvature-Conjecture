import Curvature.Initial.StripParabolic.Identities

/-!
# Parabolic reduction on one graph prefix

The coefficient estimates are the incoming estimates on this very
graph. The decay assumptions are imposed only on the scalar. The
normal derivative and the parabolic source inherit the same decay.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open Parabolic.Graph (Field metric slope normal horizontal Φ)
open IncomingCoefficients (B)
open Continuity (rho a)
open MeasurableScale (Data jet)

open RicciCoordinates (Mat)
open Local (rotate)
open Continuity (Incoming)

variable {C ε r d b K : ℝ} {g k : Field} {Q : Mat 3} {p : Label → ℝ}
    {T : WithTop ℝ} {u : Incoming (rotate Q g) (rotate Q k) T}
    (H : TrialPrefix C ε g k Q u r d)

include H in
theorem graph_jets :
    Jets r (rotate Q g) u.solution.f u.solution.dt := by
  obtain ⟨_,_,_,hc,_⟩ := GraphExtension.rotated H.chart.orthogonal H.prepared u
    H.flat H.interval H.before
  exact jets hc

theorem order_of_mem (hb : b ∈ ({0,-3/2,-1/2} : Set ℝ)) : Order b := by
  simp only [mem_insert_iff,mem_singleton_iff] at hb
  rcases hb with rfl|rfl|rfl <;> constructor <;> norm_num

include H in
theorem graph (hm : IncomingMultipliers.Result r d ε (rotate Q g)
    u.solution.f u.solution.dt K) (hk : 1 ≤ K)
    (hs : d^2 * ε ≤ threshold (coefficientCost K)) (hp : Data r p)
    (hz : ∀ y, p (-2,y) = 0) (o : Order b) :
    mixed r (b+2) (cast p) + top r (b+1) (cast p) +
      mixed r b (cast (N r (rotate Q g) u.solution.f u.solution.dt p)) ≤
      ENNReal.ofReal (cost (coefficientCost K)) *
        mixed r b (cast (L r (rotate Q g) u.solution.f u.solution.dt p)) := by
  have hj := graph_jets H
  have h := H.toNormalizedPrefix.measures
  exact estimate (cast_data hp) (cast_data (normal_data hp h hj))
    (cast_data (source_data hp h hj)) (identities h hj hp) (fun y => by simp [cast,hz])
      (coefficientCost_one hk) (mul_nonneg (sq_nonneg d) H.positive.le) hs
      (fun _ ht => slice_bounds h hm hk H.positive.le ht) o

end Curvature.Initial.StripParabolic
