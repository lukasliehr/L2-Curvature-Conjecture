import Curvature.ClassicalLapse.MetricComparison
import Curvature.Hilbert.NFTensorBounds.Transport
import Curvature.Hilbert.NFTensorBounds.Tensor

/-!
# Intrinsic tensor bounds in a normal-flow family

Lemma 6.25 (`st:hilbert-b:nf-tensor-bounds`). The fixed volume and
dual metric comparison transport the sharp scalar constant. The same
constant then works at every covariant rank. The end data are
`Family.ends`, obtained from `Family.chart_comparison`; smooth tensor
norms agree on the Borel and completed measures by `tensor_size`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
namespace Family
open Hilbert
open Tensor (Field RegularOn covariantDerivative)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {a b base : ℝ} (F : Family A a b base)
    (t : ℝ) (ht : t ∈ Icc a b)

theorem sobolev_at : Hilbert.ManifoldEnergy.SobolevBound (F.metric t ht) F.S :=
  sobolev_transport F.sobolev F.one_le_C (F.metric_comparison t ht) (F.measure_eq t ht)

variable {r : ℕ} {T : Field X M 0 r}

theorem tensor_six
    (hT : RegularOn Initial.basis ∞ T univ)
    (h₀ : (F.metric t ht).tensorL2 T < ⊤)
    (h₁ : (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T) < ⊤) :
    eLpNorm (fun x => (F.metric t ht).tensorNorm (T x)) 6 (volumeMeasure (F.metric t ht)) ≤ ENNReal.ofReal F.S * (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T) :=
  NFTensorBounds.six (F.ends t ht) (F.sobolev_at t ht) hT h₀ h₁

theorem tensor_sup
    (hT : RegularOn Initial.basis ∞ T univ)
    (h₀ : (F.metric t ht).tensorL2 T < ⊤)
    (h₁ : (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T) < ⊤)
    (h₂ : (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T)) < ⊤) (x : M) :
    ENNReal.ofReal ((F.metric t ht).tensorNorm (T x)) ≤ ENNReal.ofReal F.S * (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T) +
      ENNReal.ofReal (4 * F.S^2) * (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T)) :=
  NFTensorBounds.supremum (F.ends t ht) (F.sobolev_at t ht) hT h₀ h₁ h₂ x

theorem tensor_infty
    (hT : RegularOn Initial.basis ∞ T univ)
    (h₀ : (F.metric t ht).tensorL2 T < ⊤)
    (h₁ : (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T) < ⊤)
    (h₂ : (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T)) < ⊤) :
    tensorSize (F.metric t ht) ⊤ T ≤ ENNReal.ofReal F.S * (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T) +
      ENNReal.ofReal (4 * F.S^2) * (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T)) := by
  rw [tensor_size_top (F.metric t ht) hT]
  exact iSup_le (F.tensor_sup t ht hT h₀ h₁ h₂)

theorem tensor_uniform
    (hT : RegularOn Initial.basis ∞ T univ)
    (h₀ : (F.metric t ht).tensorL2 T < ⊤)
    (h₁ : (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T) < ⊤)
    (h₂ : (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T)) < ⊤) :
    (⨆ x, ENNReal.ofReal ((F.metric t ht).tensorNorm (T x))) ≤ ENNReal.ofReal (max F.S (4 * F.S^2)) *
      ((F.metric t ht).tensorL2 T + (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T) + (F.metric t ht).tensorL2 (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric (covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric T))) := by
  rw [mul_add,mul_add]
  refine (iSup_le (F.tensor_sup t ht hT h₀ h₁ h₂)).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _).trans le_add_self
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Family
end Curvature.ClassicalLapse
