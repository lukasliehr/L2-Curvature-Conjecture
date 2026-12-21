import Curvature.Registration.Family.WindowEnergy.Sum
import Curvature.Registration.Family.Member.Energy

/-!
# Family flux sum and one-step physical energy

Lemma 125.18 (`st:fd188-2:window`). Use the same signed input,
scale and full-face flux in every member, including those away
from the chosen endpoints of the physical window.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Registered
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {W : StripWindow K v₀} {F : FamilyConstants} {A : SignedReference s cStar Cext M η}
    {ι : Type*} (P : Registered W F A ι)
    (hs : 2*M*η ≤ 1/2) (hb : 36 * Regional.bulkConstant (2*M) * η ≤ 1)

include hs hb

theorem window_energy :
    (∑' i, (P.I i).fullFlux ^ 2) ≤ 2 * ENNReal.ofReal F.CE * F.N *
      ENNReal.ofReal W.r * W.dev.curvatureSize W.a ^ 2 ∧
    W.dev.curvatureSize W.b ^ 2 ≤ ENNReal.ofReal F.CE * F.N * W.dev.curvatureSize W.a ^ 2 :=
  P.sums_of_member _ (fun i => (P.I i).member hs hb)

theorem flux_finite : (∑' i, (P.I i).fullFlux ^ 2) < ⊤ :=
  P.flux_finite_of_member _ (fun i => (P.I i).member hs hb)

end Curvature.Registration.Family.Registered
