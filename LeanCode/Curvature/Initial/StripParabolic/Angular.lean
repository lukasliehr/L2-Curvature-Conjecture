import Curvature.Initial.StripParabolic.Comparison
import Curvature.Initial.StripParabolic.Endpoint

/-!
# The angular strip parabolic bound

At upper time two this is the predicate used for each scalar in
the angular first and second variation estimates. The forcing norm
is finite by the inherited decay, independently of its assumed
finiteness in that predicate.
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

open Local (rotate)
open ForcedStrip (Phase S2)
open Angular (Sphere)
open RicciCoordinates (form Mat)
open Parabolic.Graph (Ambient)


variable {F : Phase} {w : Sphere} {C ε d b K : ℝ} {g k : Field} {T : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) T}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d)
    (hm : IncomingMultipliers.Result 2 d ε (rotate (F.Q w) g)
      u.solution.f u.solution.dt K) (hk : 1 ≤ K)
    (hs : d^2 * ε ≤ threshold (coefficientCost K))
    (he : EqOn (F.f w) u.solution.f (box 2))
    (hf : S2 F) {φ : Ambient → ℝ} (hd : DifferentiableOn ℝ φ (F.S w))
    (hp : Data 2 (φ ∘ F.X w))

include H hm hk hs he hf hd hp in
theorem angular (o : Order b) :
    F.ParabolicBound w g (cost (coefficientCost K)) b φ := by
  intro hz _
  have hx : ∀ y, (φ ∘ F.X w) (-2,y) = 0 := by
    intro y
    have hz' : ((-2:ℝ),y) ∈ box 2 := ⟨left_mem_Icc.mpr (by norm_num),trivial⟩
    exact hz _ ⟨F.mem w hz',F.u_X w hz'⟩
  have ht := H.toNormalizedPrefix.measures
  have hg := H.prepared.local_data.positive
  have hn := Transport.normal_eq ht H.prefix he hf hg hd
  have hL := Transport.source_eq ht H.prefix he hf hg hd
  have hj := graph_jets H
  have hn' := equivalent (normal_data hp ht hj) hn
  have hL' := equivalent (source_data hp ht hj) hL
  rw [Phase.parabolicSize,mixed_eq_strip hp o.high,top_eq_strip,mixed_eq_strip hn' o.base,
    mixed_eq_strip hL' o.base]
  have en : EqOn (cast (F.nScalar g w φ ∘ F.X w))
      (cast (N 2 (rotate (F.Q w) g) u.solution.f u.solution.dt (φ ∘ F.X w))) (box 2) :=
    fun _ hz => congrArg Complex.ofReal (hn hz)
  have eL : EqOn (cast (F.L g w φ ∘ F.X w))
      (cast (L 2 (rotate (F.Q w) g) u.solution.f u.solution.dt (φ ∘ F.X w))) (box 2) :=
    fun _ hz => congrArg Complex.ofReal (hL hz)
  rw [mixed_congr en,mixed_congr eL]
  exact graph H hm hk hs hp hx o

end Curvature.Initial.StripParabolic
