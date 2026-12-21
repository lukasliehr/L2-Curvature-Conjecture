import Curvature.ClassicalLapse.Notation.Sizes
import Curvature.Hilbert.CovariantProducts.Regular
import Curvature.Sequence.InitialHierarchy

/-!
# Individual L² entries of the intrinsic size

The order-zero second form is included separately in the defining
packet. For higher orders use exactly the preceding packet index.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure)
open Hilbert
open Tensor (Field RegularOn covariantDerivative)
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace Family
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {a b base : ℝ} (F : Family A a b base)
    (t : ℝ) (ht : t ∈ Icc a b)


def kJet (j : ℕ) := (F.metric t ht).covJets (F.k_regular t ht).coarea j

theorem kJet_regular (j : ℕ) : RegularOn Initial.basis ∞ (F.kJet t ht j) univ :=
  jets_regular (F.metric t ht) (F.k_regular t ht) j

theorem kJet_succ (j : ℕ) :
    F.kJet t ht (j+1) = covariantDerivative Initial.basis (F.metric t ht).toSmoothMetric (F.kJet t ht j) :=
  (F.metric t ht).covJets_succ (F.k_regular t ht).coarea j

theorem k_two (j : ℕ) :
    (F.metric t ht).tensorL2 (F.kJet t ht j) ≤ ENNReal.ofReal (F.Q (j-1)) := by
  cases j with
  | zero =>
    exact le_trans (b := F.packet t ht 0) le_self_add (F.packet_le t ht _)
  | succ j =>
    exact ((F.metric t ht).intrinsic_le (F.k_regular t ht).coarea (le_refl j)).2.trans
      (le_add_self.trans (F.packet_le t ht j))

theorem k_two_finite (j : ℕ) : (F.metric t ht).tensorL2 (F.kJet t ht j) < ⊤ :=
  (F.k_two t ht j).trans_lt ENNReal.ofReal_lt_top

theorem ricci_two (j : ℕ) :
    (F.metric t ht).tensorL2 ((F.metric t ht).ricciJetTensor j) ≤ ENNReal.ofReal (F.Q j) :=
  ((F.metric t ht).intrinsic_le (F.k_regular t ht).coarea (le_refl j)).1.trans
    (le_add_self.trans (F.packet_le t ht j))

theorem ricci_two_finite (j : ℕ) :
    (F.metric t ht).tensorL2 ((F.metric t ht).ricciJetTensor j) < ⊤ :=
  (F.ricci_two t ht j).trans_lt ENNReal.ofReal_lt_top

end Family
end Curvature.ClassicalLapse
