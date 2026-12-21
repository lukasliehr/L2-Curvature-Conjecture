import Curvature.Weighted.Elliptic.Critical.Compact.Estimate
import Curvature.Weighted.Elliptic.Critical.Compact.Laplace

/-!
# Compact bounds at the central weight

Steps 2 and 3 of `sc:weighted-elliptic:scalar-critical`. The
single finite coefficient for all pieces is a function only of
the fixed core atlas, comparison factor, outer radius and common
recovery constant. The same coefficient works for zero data.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic

open Hilbert.ManifoldEnergy (covector)
open Harmonic (metricMatrix volumeMeasure)
open Sobolev (classicalGradient axis)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {R Λ : ℝ} {C : ℝ≥0∞}


namespace CoreAtlas

variable (A : CoreAtlas M)

def compactCost (Λ R : ℝ) (C : ℝ≥0∞) := (1 + 4 + Recovery.traceCost R) *
  (A.partitionCost R * (C * compactInputCost Λ R))

theorem compactCost_finite (Λ R : ℝ) (hC : C < ⊤) : A.compactCost Λ R C < ⊤ :=
  ENNReal.mul_lt_top (by unfold Recovery.traceCost; finiteness)
    (ENNReal.mul_lt_top (A.partitionCost_finite R)
      (ENNReal.mul_lt_top hC (compactInputCost_finite Λ R)))

end CoreAtlas

namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f : M → ℝ} {b : A.Energy}

variable (hV : A.Potential V) (hR : A.R₀ ≤ R) (hC : A.RecoveryBound V R C)
    (h : A.EnergySolution V f b)

include hV hR hC h

private theorem scale_piece (i : A.Index) {m : ℝ≥0∞} (hm : m ≤ 1 + 4 + Recovery.traceCost R) :
    m * Recovery.size ⊤ 2 (A.compactK R i) (A.scalarPiece b.value i) ≤
      A.compactCost A.Λ R C * A.compactData f b := by
  refine (mul_le_mul' hm (A.compact_product_bound hV hR hC h i)).trans_eq ?_
  exact (mul_assoc _ _ _).symm

theorem compact_piece (i : A.Index) :
    Recovery.size ⊤ 2 (A.compactK R i) (A.scalarPiece b.value i) ≤
      A.compactCost A.Λ R C *
        (eLpNorm (fun p => A.w p * f p) 2 A.μ + ‖b‖ₑ + ‖b.value‖ₑ) := by
  simpa only [one_mul,compactData] using A.scale_piece hV hR hC h i
    (m := 1) (le_self_add.trans le_self_add)

theorem compact_core (i : Fin A.nc) :
    coreSq 2 (A.scalarPiece b.value (.inr i)) ^ (1/2:ℝ) ≤
      A.compactCost A.Λ R C *
        (eLpNorm (fun p => A.w p * f p) 2 A.μ + ‖b‖ₑ + ‖b.value‖ₑ) :=
  (A.core_fourier (h.local_two hV) R i).trans
    (A.scale_piece hV hR hC h (.inr i) (le_add_self.trans le_self_add))

theorem compact_end (i : Fin A.ne) :
    eLpNorm (fun x => weight x * Euclidean.laplace (A.scalarPiece b.value (.inl i)) x) 2
      (volume.restrict (Metric.closedBall 0 (2*R))) ≤
      A.compactCost A.Λ R C *
        (eLpNorm (fun p => A.w p * f p) 2 A.μ + ‖b‖ₑ + ‖b.value‖ₑ) :=
  (A.end_trace (h.local_two hV) R i).trans (A.scale_piece hV hR hC h (.inl i) le_add_self)

end AtlasData
end Curvature.Weighted.Elliptic
