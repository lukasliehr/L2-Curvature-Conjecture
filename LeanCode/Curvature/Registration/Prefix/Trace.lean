import Curvature.Registration.Prefix.Trace.Action
import Curvature.Registration.Prefix.Trace.Overlap

/-!
# Graph data for the full curvature derivatives

Lemma 130.14 (`jet:trace`). The graph and individual estimates apply
to every member. The family estimate uses the same transported sets
and the actual observer norms on the lower physical leaf.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace Family.Registered

open JetTrace
open Sequence (ellTwo)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    {ι : Type*} (P : Registered W F A ι) {p j : ℕ}

theorem jetInput_sum (hp : 1 ≤ p) (hj : p ≤ j) :
    ellTwo (fun i => (P.I i).jetInput p) ≤
      ENNReal.ofReal (factor F M j) * (ENNReal.ofReal (√F.N) * W.jetSize p W.a) :=
  (ell_bound (fun i => (P.I i).jetInput_le hp hj)).trans
    (mul_le_mul_right (P.J_sum hp) _)

theorem jet_trace (hp : 1 ≤ p) (hj : p ≤ j) :
    (∀ i, eLpNorm (P.I i).graphA 4 (P.I i).cut.graphVolume ≤
        ENNReal.ofReal (graphFactor F M * (F.C' * η))) ∧
    (∀ i, (P.I i).jetInput p ≤ ENNReal.ofReal (factor F M j) * (P.I i).J p) ∧
    ellTwo (fun i => (P.I i).jetInput p) ≤
      ENNReal.ofReal (factor F M j) * (ENNReal.ofReal (√F.N) * W.jetSize p W.a) :=
  ⟨fun i => (P.I i).graph_connection_four,fun i => (P.I i).jetInput_le hp hj,
    P.jetInput_sum hp hj⟩

end Family.Registered
end Curvature.Registration
