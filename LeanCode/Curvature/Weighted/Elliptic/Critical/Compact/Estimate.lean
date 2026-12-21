import Curvature.Weighted.Elliptic.Critical.Compact.Transfer
import Curvature.Weighted.Elliptic.Critical.Compact.Recovery
import Curvature.Weighted.Elliptic.Critical.Compact.Product

/-!
# Compact part of the central inverse estimate

For Step 2 of `sc:weighted-elliptic:scalar-critical`, the size
of the collar depends on the specified compact pair, and all
input integrals are bounded on that very collar. No constants
of the global inverse enter these estimates.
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


def compactInputCost (Λ R : ℝ) :=
  ENNReal.ofReal (Λ ^ (3/4:ℝ)) + (volume (Metric.ball (0:X) (4*R)) ^ (1/3:ℝ) *
    ENNReal.ofReal (Λ ^ (1/4:ℝ)) + ENNReal.ofReal (Λ ^ (5/4:ℝ)))

theorem compactInputCost_finite (Λ R : ℝ) : compactInputCost Λ R < ⊤ := by
  have hh : volume (Metric.ball (0:X) (4*R)) < ⊤ := measure_ball_lt_top
  unfold compactInputCost
  finiteness

namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f : M → ℝ} {b : A.Energy}

def compactData (f : M → ℝ) (b : A.Energy) :=
  eLpNorm (fun p => A.w p * f p) 2 A.μ + ‖b‖ₑ + ‖b.value‖ₑ

theorem compact_input (hR : A.R₀ ≤ R) (f : M → ℝ) (b : A.Energy) (i : A.Index) :
    eLpNorm (f ∘ (A.chart i).symm) 2 (volume.restrict (A.compactPlus R i)) +
      Recovery.size (target (A.chart i)) 1 (A.compactPlus R i) (b.value ∘ (A.chart i).symm) ≤
      compactInputCost A.Λ R * A.compactData f b := by
  have hm := A.compactPlus_target hR i
  have hμ := Measure.restrict_mono_set (volume : Measure X) hm
  have hvol : volume (A.compactPlus R i) ≤ volume (Metric.ball (0:X) (4*R)) :=
    measure_mono ((A.compactPlus_inside hR i).trans (A.compactO_ball hR i))
  have hs : Recovery.size (target (A.chart i)) 1 (A.compactPlus R i)
        (b.value ∘ (A.chart i).symm) ≤
      eLpNorm (b.value ∘ (A.chart i).symm) 2 (volume.restrict (A.compactPlus R i)) +
      eLpNorm (gradient (target (A.chart i)) (b.value ∘ (A.chart i).symm)) 2
        (volume.restrict (A.compactPlus R i)) := by
    apply le_of_sq_eNorm
    rw [Recovery.one_sq]
    simpa only [ENNReal.rpow_two] using ENNReal.add_rpow_le_rpow_add
      (eLpNorm (b.value ∘ (A.chart i).symm) 2 (volume.restrict (A.compactPlus R i)))
      (eLpNorm (gradient (target (A.chart i)) (b.value ∘ (A.chart i).symm)) 2
        (volume.restrict (A.compactPlus R i))) (by norm_num : (1:ℝ) ≤ 2)
  rw [compactInputCost,add_mul,add_mul,mul_assoc]
  refine add_le_add ((eLpNorm_mono_measure _ hμ).trans ((A.chart_source_bound f i).trans
    (mul_le_mul_right (le_self_add.trans le_self_add) _))) (hs.trans (add_le_add ?_ ?_))
  · exact (A.chart_value_two b i hm).trans (mul_le_mul'
      (ENNReal.rpow_le_rpow hvol (by norm_num)) (mul_le_mul_right le_add_self _))
  · exact (eLpNorm_mono_measure _ hμ).trans ((A.chart_gradient_bound b i).trans
      (mul_le_mul_right (le_add_self.trans le_self_add) _))

theorem compact_local (hR : A.R₀ ≤ R) (hC : A.RecoveryBound V R C)
    (h : A.EnergySolution V f b) (i : A.Index) :
    Recovery.size (target (A.chart i)) 2 (A.compactK R i) (b.value ∘ (A.chart i).symm) ≤
      C * compactInputCost A.Λ R * A.compactData f b := by
  rw [mul_assoc]
  exact (hC.estimate i (h.chart (A.atlas i))).trans (mul_le_mul_right (A.compact_input hR f b i) _)

theorem compact_product_bound (hV : A.Potential V) (hR : A.R₀ ≤ R)
    (hC : A.RecoveryBound V R C) (h : A.EnergySolution V f b) (i : A.Index) :
    Recovery.size ⊤ 2 (A.compactK R i) (A.scalarPiece b.value i) ≤
      A.partitionCost R * (C * compactInputCost A.Λ R) * A.compactData f b := by
  rw [mul_assoc]
  exact (A.compact_product hR (h.local_two hV) i).trans
    (mul_le_mul_right (A.compact_local hR hC h i) _)

end AtlasData
end Curvature.Weighted.Elliptic
