import Curvature.Weighted.Elliptic.Lapse.Comparison
import Curvature.Weighted.Elliptic.Lapse.Representatives

/-!
# Positive normalized lapse with an explicit margin

Proposition `sc:weighted-elliptic:normalized-lapse`. The real
inverse for the specified potential supplies the complementary
lapse, and the zero-potential inverse supplies the barrier. Both
use the same source, the same atlas and a common exterior radius.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic (laplacian volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "L" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}


namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f : M → ℝ} (hV : A.Potential V)

set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 520000


theorem lapse_of_budget {C P : ℝ} (hc : 0 ≤ C)
    (hu : ‖A.inverse A.zero_potential (A.sourceClass hV.weighted)‖ ≤ C * A.sourceSize V)
    (hp : A.sourceSize V ≤ P) (x : M) :
    Real.exp (-((A.centralCost A.Λ).toReal * C * P)) ≤ A.lapse hV x := by
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (A.lapse_lower hV x)
  rw [mul_assoc]
  exact (A.psi_bound hV x).trans
    (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hp hc)) ENNReal.toReal_nonneg)

theorem normalized_lapse :
    A.MemScalar 2 (-1/2) (fun p => 1 - A.lapse hV p) ∧ A.MemScalar 2 (-1/2) (A.psi hV) ∧
    ContMDiff I L ∞ (A.lapse hV) ∧ ContMDiff I L ∞ (A.psi hV) ∧
    (∀ x, 0 < Real.exp (-sSup (range (A.psi hV))) ∧
      Real.exp (-sSup (range (A.psi hV))) ≤ Real.exp (-A.psi hV x) ∧
      Real.exp (-A.psi hV x) ≤ A.lapse hV x ∧ A.lapse hV x ≤ 1 ∧ 0 ≤ A.psi hV x) ∧
    (∀ ε > 0, ∃ R : ℝ, 2*A.R₀ ≤ R ∧
      ∀ i, ∀ p ∈ Green.endTail (A.ends i) R, ‖A.lapse hV p - 1‖ < ε) ∧
    A.Vanishes (A.psi hV) ∧
    sSup (range (A.psi hV)) ≤ (A.centralCost A.Λ).toReal *
      (A.scalarNorm 2 (-1/2) (A.psi hV)).toReal ∧
    ∃ R C D, A.R₀ ≤ R ∧ 7*A.error V R ≤ 1/2 ∧ 7*A.error 0 R ≤ 1/2 ∧
      A.RecoveryBound V R C ∧ A.RecoveryBound 0 R D ∧
      (A.centralCost A.Λ).toReal * (A.scalarNorm 2 (-1/2) (A.psi hV)).toReal ≤
        (A.centralCost A.Λ).toReal * (A.inverseCost A.Λ R D * (1+A.Hg+A.Sg*A.Hg)) *
          A.sourceSize V := by
  obtain ⟨R,C,D,hR,h₁,h₂,hC,hD⟩ := A.common_radius hV
  rw [A.psi_norm hV]
  refine ⟨A.complement_mem hV,A.psi_mem hV,A.lapse_smooth hV,A.psi_smooth hV,?_,
    A.lapse_limit hV,A.psi_decay hV,A.psi_sup hV,R,C,D,hR,h₁,h₂,hC,hD,
    A.psi_estimate hV hR h₂ hD⟩
  intro x
  obtain ⟨hp,hl,hh,hu⟩ := A.lapse_margin hV x
  exact ⟨hp,hl,hh,hu,A.psi_nonneg hV x⟩

end AtlasData
end Curvature.Weighted.Elliptic
