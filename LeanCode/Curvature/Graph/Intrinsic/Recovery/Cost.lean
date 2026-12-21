import Curvature.Graph.Intrinsic.Recovery.Depth
import Curvature.Graph.Intrinsic.Recovery.Leaf
import Curvature.Graph.Intrinsic.Integration
import Curvature.Graph.Intrinsic.Geometry

/-!
# Uniform constants for intrinsic recovery

For `st:a15-induced:persistence`, only the fixed wave plan and
the indicated finite list of caps enter the positive constant.
In particular no member, parameter value, or higher derivative
of the graph height enters it.
-/

open Filter MeasureTheory Set IsManifold Manifold Module
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold 𝓘(ℝ,X) ∞ Y] {r R Λ M : ℝ} {a : ℕ} {L : Layout Y r R a}
    (Z : Plan L Λ M)

set_option synthInstance.maxSize 1024

def observerCost (B : ℕ → ℝ) (j : ℕ) :=
  transferCost Z.selection (FirstJets.gramBound Z.c.C Z.c.a) (ambientFactor Z j)
    (ambientCost Z B j)

theorem observerCost_finite (B : ℕ → ℝ) (j : ℕ) : observerCost Z B j < ⊤ :=
  transferCost_finite _ _ _ (ambientCost_finite Z B j)

theorem lower_positive : 0 < Geometry.lower r (FirstJets.gramBound Z.c.C Z.c.a) :=
  Geometry.lower_pos L.r_mem.1 (FirstJets.gramBound_pos Z.c.C_ge _)

def sizeCost (B : ℕ → ℝ) (q : ℕ) :=
  intrinsicCost (observerCost Z B) (lower_positive Z) q

theorem sizeCost_pos (B : ℕ → ℝ) (q : ℕ) : 0 < sizeCost Z B q := intrinsicCost_pos ..

theorem sizeCost_congr {B B' : ℕ → ℝ} (q : ℕ) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/4)) {n : ℕ}
    (hn : (((max 1 q : ℕ):ℝ)+3)/ε < (n:ℝ))
    (h : ∀ i, 3 ≤ i → i ≤ n+3 → B i = B' i) :
    sizeCost Z B q = sizeCost Z B' q := by
  let m := max 1 q
  have heq (j : ℕ) (hj : j ≤ m) : observerCost Z B j = observerCost Z B' j := by
    unfold observerCost
    rw [ambientCost_congr Z j (B' := B') fun a h₁ h₂ =>
      h a h₁ (h₂.trans (depth_le he hn hj))]
  have hs : ∑ j ∈ Finset.range (m+1), observerCost Z B j =
      ∑ j ∈ Finset.range (m+1), observerCost Z B' j :=
    Finset.sum_congr rfl fun j hj => heq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  dsimp only [sizeCost,intrinsicCost]
  unfold m at hs
  rw [heq 0 (Nat.zero_le _),hs]

end Curvature.Graph.Intrinsic
