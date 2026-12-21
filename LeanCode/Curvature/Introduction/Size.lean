import Curvature.Introduction.Size.Norm
import Curvature.Introduction.Size.Ricci

/-!
# Intrinsic sizes and the initial sequence

Definition `st:zp-s001:initial-size`. Each order combines a Ricci
derivative and one more derivative of the second form. The latter is
an intrinsic covariant derivative on the same labels. The extended
sum requires no integrability assumption, even on a noncompact slice.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)

namespace IsRiemannian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g k : BilinearField I M} (hg : IsRiemannian I g)
    (hk : Coarea.RegularTensor I Initial.basis ∞ (Tensor.ofFormField k))

omit [SecondCountableTopology M] in
theorem intrinsic_measurable (j : ℕ) :
    (Measurable fun p => ENNReal.ofReal (hg.tensorNorm (hg.ricciJetTensor j p) ^ 2)) ∧
    (Measurable fun p => ENNReal.ofReal (hg.tensorNorm (hg.covJets hk (j+1) p) ^ 2)) :=
  ⟨hg.measurable_ricciJet_sq (chartExtensions_of_smooth contMDiff_id) j,
    hg.measurable_tensorNorm_sq (hg.covJets_regular hk (j+1))⟩

def intrinsicTerm (j : ℕ) : ℝ≥0∞ :=
  hg.tensorL2 (hg.ricciJetTensor j) + hg.tensorL2 (hg.covJets hk (j+1))

def intrinsicSize (m : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m+1), hg.intrinsicTerm hk j

theorem intrinsicSize_zero :
    hg.intrinsicSize hk 0 = hg.tensorL2 (hg.ricciJetTensor 0) +
      hg.tensorL2 (Tensor.covariantDerivative Initial.basis hg.toSmoothMetric
        (Tensor.ofFormField k)) := by
  rw [intrinsicSize,Finset.sum_range_one,intrinsicTerm,covJets_succ,covJets_zero]

theorem intrinsicSize_mono : Monotone (hg.intrinsicSize hk) :=
  Introduction.Background.partial_sums _

theorem intrinsicTerm_le {j m : ℕ} (hj : j ≤ m) :
    hg.intrinsicTerm hk j ≤ hg.intrinsicSize hk m :=
  Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem intrinsic_le {j m : ℕ} (hj : j ≤ m) :
    hg.tensorL2 (hg.ricciJetTensor j) ≤ hg.intrinsicSize hk m ∧
    hg.tensorL2 (hg.covJets hk (j+1)) ≤ hg.intrinsicSize hk m :=
  ⟨le_self_add.trans (hg.intrinsicTerm_le hk hj),le_add_self.trans (hg.intrinsicTerm_le hk hj)⟩

theorem intrinsicSize_lt_top_iff {m : ℕ} :
    hg.intrinsicSize hk m < ⊤ ↔ ∀ j ≤ m,
      hg.tensorL2 (hg.ricciJetTensor j) < ⊤ ∧ hg.tensorL2 (hg.covJets hk (j+1)) < ⊤ := by
  simp only [intrinsicSize,ENNReal.sum_lt_top,Finset.mem_range,Nat.lt_succ_iff,
    intrinsicTerm,ENNReal.add_lt_top]

theorem intrinsic_memLp {j m : ℕ} (hj : j ≤ m) (hm : hg.intrinsicSize hk m < ⊤) :
    MemLp (fun p => hg.tensorNorm (hg.ricciJetTensor j p)) 2 (Harmonic.volumeMeasure hg) ∧
    MemLp (fun p => hg.tensorNorm (hg.covJets hk (j+1) p)) 2 (Harmonic.volumeMeasure hg) := by
  obtain ⟨h₁,h₂⟩ := (hg.intrinsicSize_lt_top_iff hk).mp hm j hj
  exact ⟨⟨(hg.continuous_tensorNorm_regular (hg.regular_ricciJetTensor
    (chartExtensions_of_smooth contMDiff_id) Initial.basis j)).aestronglyMeasurable,h₁⟩,
    ⟨(hg.continuous_tensorNorm_regular (hg.covJets_regular hk (j+1))).aestronglyMeasurable,h₂⟩⟩

/-- All indices and the underlying volume agree with the spatial scaling laws. -/
theorem intrinsicTerm_scale {r : ℝ} (hr : 0 < r)
    (hg' : IsRiemannian I ((r^2)⁻¹ • g)) {k' : BilinearField I M}
    (hk' : Coarea.RegularTensor I Initial.basis ∞ (Tensor.ofFormField k'))
    (he : Tensor.ofFormField k' = r⁻¹ • Tensor.ofFormField k) (j : ℕ) :
    hg'.intrinsicTerm hk' j = ENNReal.ofReal (r ^ ((j:ℝ) + 1/2)) * hg.intrinsicTerm hk j := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h₁ := Scaling.ricci_scaling b hg hr hg' j univ
  have h₂ := Scaling.second_scaling b hg hr hg' (chartExtensions_of_smooth contMDiff_id)
    hk hk' he j univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at h₁ h₂
  rw [intrinsicTerm,intrinsicTerm,mul_add]
  exact congrArg₂ (· + ·) h₁ h₂

end IsRiemannian

namespace MaximalData

variable (D : MaximalData)

def P (m : ℕ) : ℝ≥0∞ := D.metric.intrinsicSize D.k_regular.coarea m

theorem P_zero : D.P 0 = D.metric.tensorL2 (D.metric.ricciJetTensor 0) +
    D.metric.tensorL2 (Tensor.covariantDerivative Initial.basis D.metric.toSmoothMetric
      (Tensor.ofFormField D.k)) :=
  D.metric.intrinsicSize_zero D.k_regular.coarea

theorem P_mono : Monotone D.P := D.metric.intrinsicSize_mono D.k_regular.coarea

theorem P_lt_top_iff {m : ℕ} : D.P m < ⊤ ↔ ∀ j ≤ m,
    D.metric.tensorL2 (D.metric.ricciJetTensor j) < ⊤ ∧
    D.metric.tensorL2 (D.metric.covJets D.k_regular.coarea (j+1)) < ⊤ :=
  D.metric.intrinsicSize_lt_top_iff D.k_regular.coarea

end MaximalData
end Curvature
