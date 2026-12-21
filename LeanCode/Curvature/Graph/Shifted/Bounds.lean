import Curvature.Weighted.Elliptic.Potential
import Curvature.Weighted.Elliptic.Conjugation
import Curvature.Weighted.Elliptic.UniformCentral

/-!
# Uniform coefficients for shifting the Jacobi inverse

Lemma 28.18. First cap the operator with zero potential at the
common metric bounds. Use that single bound in both corrections.
The central inverse estimate uses the partition source norm, so
the change of weight can be chosen before the family member.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M) (Λ : ℝ) {Q G Q' G' : ℝ≥0∞}

theorem laplaceCost_mono (hQ : Q ≤ Q') (hG : G ≤ G') (q : A.Index) :
    A.laplaceCost Λ Q G q ≤ A.laplaceCost Λ Q' G' q := by
  cases q with
  | inl i =>
    change A.endLaplaceCost Λ Q i ≤ A.endLaplaceCost Λ Q' i
    unfold endLaplaceCost
    gcongr
  | inr j =>
    change coreLaplaceCost Λ G ≤ coreLaplaceCost Λ G'
    unfold coreLaplaceCost symbolCost
    gcongr

theorem forwardCost_mono (hQ : Q ≤ Q') (hG : G ≤ G') :
    A.forwardCost Λ Q G 0 ≤ A.forwardCost Λ Q' G' 0 := by
  unfold forwardCost
  refine add_le_add le_rfl (mul_le_mul_right (add_le_add (Finset.sum_le_sum ?_) le_rfl) _)
  exact fun q _ => mul_le_mul_left (mul_le_mul_right (A.laplaceCost_mono Λ hQ hG q) _) _

end CoreAtlas

namespace JacobiData
variable (D : JacobiData M)

def correctionSize :=
  D.core.forwardCost D.Λ (ENNReal.ofReal D.B) (ENNReal.ofReal D.L₁) 0

theorem correctionSize_finite : D.correctionSize < ⊤ :=
  D.core.forwardCost_finite _ ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top (by simp)

def correctionBudget := max 1 ((D.core.cost₁ D.correctionSize).toReal +
    (D.core.cost₂ D.correctionSize).toReal)

theorem correctionBudget_one : 1 ≤ D.correctionBudget := le_max_left _ _

variable [MeasurableSpace M] [BorelSpace M]

def hilbertBudget (P : ℝ) :=
  max 1 (D.centralCost P * (D.core.sourceCost D.Λ (-5/2)).toReal)

theorem hilbertBudget_one (P : ℝ) : 1 ≤ D.hilbertBudget P := le_max_left _ _

namespace Member
variable {D} {k : BilinearField I M} (h : D.Member hg k)

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

theorem correction_small :
    ‖h.atlas.firstCorrection‖ + ‖h.atlas.secondCorrection‖ ≤ D.correctionBudget := by
  have hh : h.atlas.forwardCost h.atlas.Λ h.atlas.Qg h.atlas.Gc 0 ≤ D.correctionSize :=
    h.atlas.forwardCost_mono _ h.Qg_bound h.Gc_bound
  obtain ⟨hb,hc⟩ := h.atlas.correction_bound _ (h.atlas.J_zero_norm.trans hh)
  obtain ⟨hp,hq⟩ := D.core.costs_finite D.correctionSize_finite
  refine le_trans (add_le_add ?_ ?_) (le_max_right _ _)
  · simpa only [toReal_enorm] using! ENNReal.toReal_mono hp.ne hb
  · simpa only [toReal_enorm] using! ENNReal.toReal_mono hq.ne hc

theorem central_partition {P : ℝ} (hP : 1 ≤ P)
    (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P)
    (y : h.atlas.Space 0 (-5/2)) :
    ‖h.atlas.inverse h.mixed.potential y‖ ≤ D.hilbertBudget P * ‖y‖ := by
  refine (h.central_bound hP h.mixed.potential h.potential_bound
    (le_self_add.trans hB) y).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (h.atlas.source_bound_repr y)
    (zero_le_one.trans (D.centralCost_one P))) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y)

end Member
end JacobiData
end Curvature.Weighted.Elliptic
