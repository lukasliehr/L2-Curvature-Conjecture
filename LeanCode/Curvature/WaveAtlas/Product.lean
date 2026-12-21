import Curvature.WaveAtlas.Product.Assembly
import Curvature.WaveAtlas.Local

/-!
# Common normal product

Part 19, Lemma 132.24 (`st:fd203-3:product`). Use one quarter
of the comparison width, chosen before any family member. The
normal foliation has the required lapse, initial forms and wave
clock, and its product chart is an explicit diffeomorphism onto
the open wave image.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.PatchFamily

open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)

theorem product (hc : Flow.c Λ*T ≤ r/32) (ha : 0 < a)
    (hw : a = Local.width r Λ T J / 4) (α : A) : Nonempty (Q.Product a ha α) := by
  apply Q.of_overlap ha (by linarith [Q.width_bounds.2]) hc α
  intro i j p hi hj u v
  have ht : |p.1.val| < 2*a := abs_lt.mpr p.1.property
  exact Q.local_compare hc α i j hi hj (ht.trans (by linarith)) u v

theorem common_product (hc : Flow.c Λ*T ≤ r/32) :
    ∃ (a : ℝ) (ha : 0 < a), a < T/2 ∧ Nonempty (∀ α, Q.Product a ha α) := by
  have h := Q.width_bounds
  have ha : 0 < Local.width r Λ T J / 4 := by linarith [h.1]
  exact ⟨_,ha,by linarith [h.1,h.2],⟨fun α => (Q.product hc ha rfl α).some⟩⟩

end Curvature.WaveAtlas.PatchFamily
