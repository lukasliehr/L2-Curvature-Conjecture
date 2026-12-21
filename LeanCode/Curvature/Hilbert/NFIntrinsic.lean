import Curvature.Hilbert.NFIntrinsic.Packet
import Curvature.Hilbert.NFTensorBounds
import Curvature.Hilbert.RicciTrace

/-!
# Uniform intrinsic bounds for a normal-flow family

Lemma `st:fd006-1:nf-intrinsic`. Apply the tensor inequalities
at the given time using the transported Sobolev constant. The
curvature bound is pointwise on the full manifold.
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


def pointCost := F.S + 4*F.S^2

theorem pointCost_nonneg : 0 ≤ F.pointCost :=
  add_nonneg F.S_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))

private theorem sum_bound {u v q : ℝ≥0∞} (hu : u ≤ q) (hv : v ≤ q) :
    ENNReal.ofReal F.S * u + ENNReal.ofReal (4 * F.S^2) * v ≤
      ENNReal.ofReal F.pointCost * q := by
  rw [pointCost,ENNReal.ofReal_add F.S_nonneg (by positivity),add_mul]
  exact add_le_add (mul_le_mul_right hu _) (mul_le_mul_right hv _)

theorem k_six (j : ℕ) :
    eLpNorm (fun x => (F.metric t ht).tensorNorm (F.kJet t ht j x)) 6 (volumeMeasure (F.metric t ht)) ≤
      ENNReal.ofReal (F.S * F.Q j) := by
  have hh := F.tensor_six t ht (F.kJet_regular t ht j) (F.k_two_finite t ht j)
    (by rw [← F.kJet_succ]; exact F.k_two_finite t ht (j+1))
  rw [← F.kJet_succ] at hh
  rw [ENNReal.ofReal_mul F.S_nonneg]
  exact hh.trans (mul_le_mul_right (F.k_two t ht (j+1)) _)

theorem k_point (j : ℕ) (x : M) :
    (F.metric t ht).tensorNorm (F.kJet t ht j x) ≤ F.pointCost * F.Q (j+1) := by
  have hh := F.tensor_sup t ht (F.kJet_regular t ht j) (F.k_two_finite t ht j)
    (by rw [← F.kJet_succ]; exact F.k_two_finite t ht (j+1))
    (by rw [← F.kJet_succ,← F.kJet_succ]; exact F.k_two_finite t ht (j+2)) x
  rw [← F.kJet_succ,← F.kJet_succ] at hh
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg F.pointCost_nonneg (F.Q_nonneg _)),
    ENNReal.ofReal_mul F.pointCost_nonneg]
  exact hh.trans (F.sum_bound ((F.k_two t ht (j+1)).trans
    (ENNReal.ofReal_le_ofReal (F.Q_mono (Nat.le_succ j)))) (F.k_two t ht (j+2)))

theorem k_infty (j : ℕ) :
    eLpNorm (fun x => (F.metric t ht).tensorNorm (F.kJet t ht j x)) ⊤ (volumeMeasure (F.metric t ht)) ≤
      ENNReal.ofReal (F.pointCost * F.Q (j+1)) := by
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards with x
  rw [Real.enorm_of_nonneg (show 0 ≤ (F.metric t ht).tensorNorm (F.kJet t ht j x) from
    Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (F.k_point t ht j x)

theorem ricci_point (j : ℕ) (x : M) :
    (F.metric t ht).tensorNorm ((F.metric t ht).ricciJetTensor j x) ≤ F.pointCost * F.Q (j+2) := by
  have hh := F.tensor_sup t ht (Sequence.InitialHierarchy.ricci_regular (F.metric t ht) j)
    (F.ricci_two_finite t ht j)
    (by rw [← (F.metric t ht).ricciJetTensor_succ]; exact F.ricci_two_finite t ht (j+1))
    (by rw [← (F.metric t ht).ricciJetTensor_succ,← (F.metric t ht).ricciJetTensor_succ]
        exact F.ricci_two_finite t ht (j+2)) x
  rw [← (F.metric t ht).ricciJetTensor_succ,← (F.metric t ht).ricciJetTensor_succ] at hh
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg F.pointCost_nonneg (F.Q_nonneg _)),
    ENNReal.ofReal_mul F.pointCost_nonneg]
  exact hh.trans (F.sum_bound ((F.ricci_two t ht (j+1)).trans
    (ENNReal.ofReal_le_ofReal (F.Q_mono (Nat.le_succ _)))) (F.ricci_two t ht (j+2)))

theorem curvature_point (j : ℕ) (x : M) :
    (F.metric t ht).tensorNorm ((F.metric t ht).jetTensor j x) ≤ 9 * F.pointCost * F.Q (j+2) := by
  rw [mul_assoc]
  exact ((F.metric t ht).ricci_trace j x).trans
    (mul_le_mul_of_nonneg_left (F.ricci_point t ht j x) (by norm_num))

theorem nf_intrinsic (j : ℕ) :
    (F.metric t ht).tensorL2 (F.kJet t ht j) ≤ ENNReal.ofReal (F.Q (j-1)) ∧
    eLpNorm (fun x => (F.metric t ht).tensorNorm (F.kJet t ht j x)) 6 (volumeMeasure (F.metric t ht)) ≤
      ENNReal.ofReal (F.S * F.Q j) ∧
    eLpNorm (fun x => (F.metric t ht).tensorNorm (F.kJet t ht j x)) ⊤ (volumeMeasure (F.metric t ht)) ≤
      ENNReal.ofReal (F.pointCost * F.Q (j+1)) ∧
    (⨆ x, ENNReal.ofReal ((F.metric t ht).tensorNorm ((F.metric t ht).jetTensor j x))) ≤
      ENNReal.ofReal (9 * F.pointCost * F.Q (j+2)) :=
  ⟨F.k_two t ht j,F.k_six t ht j,F.k_infty t ht j,
    iSup_le fun x => ENNReal.ofReal_le_ofReal (F.curvature_point t ht j x)⟩

end Family
end Curvature.ClassicalLapse
