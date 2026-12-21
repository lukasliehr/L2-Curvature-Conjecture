import Curvature.Green.LogLapse.Basic
import Curvature.Analysis.ExtendedNorm

/-!
# Measurable scalar lengths and the input bounds

For `st:global-maximal:lapse-W2`, restrict the three extended norms to
any measurable region. In particular squaring the second form's length
converts the fourth norm to a second norm without changing the constant.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {k : Tensor.Field X M 0 2} {w : M → ℝ}

theorem continuous_K (hk : Tensor.RegularOn Initial.basis ∞ k univ) : Continuous (K hg k) :=
  hg.continuous_tensorNorm_regular hk.coarea

theorem continuous_dK (hk : Tensor.RegularOn Initial.basis ∞ k univ) : Continuous (dK hg k) :=
  hg.continuous_tensorNorm_regular
    (Tensor.smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hk).coarea

theorem continuous_R : Continuous (R hg) :=
  hg.continuous_tensorNorm_regular
    (hg.regular_ricciJetTensor (chartExtensions_of_smooth contMDiff_id) Initial.basis 0)

theorem continuous_P (hw : ContMDiff I 𝓘(ℝ) ∞ w) : Continuous (P hg w) :=
  hg.continuous_tensorNorm_regular
    (Tensor.smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
      (Tensor.smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
        (Tensor.smooth_scalar Initial.basis isOpen_univ hw.contMDiffOn))).coarea

theorem continuous_z (hw : ContMDiff I 𝓘(ℝ) ∞ w) : Continuous (z hg w) :=
  hg.continuous_differentialNorm (hw.of_le (by simp))

theorem V_norm (k : Tensor.Field X M 0 2) [MeasurableSpace M] (μ : Measure M) :
    eLpNorm (V hg k) 2 μ = eLpNorm (K hg k) 4 μ ^ 2 := by
  have he := Sequence.extended_norm_square μ 2 (K hg k)
  rw [show (2:ℝ≥0∞) * 2 = 4 by norm_num] at he
  exact he

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

structure Input (k : Tensor.Field X M 0 2) (A : ℝ) : Prop where
  regular : Tensor.RegularOn Initial.basis ∞ k univ
  nonneg : 0 ≤ A
  second : eLpNorm (V hg k) 2 (volumeMeasure hg) ≤ ENNReal.ofReal A
  derivative : eLpNorm (dK hg k) 2 (volumeMeasure hg) ≤ ENNReal.ofReal A
  ricci : eLpNorm (R hg) 2 (volumeMeasure hg) ≤ ENNReal.ofReal A

theorem input_of_sum {A : ℝ} (hA : 0 ≤ A) (hk : Tensor.RegularOn Initial.basis ∞ k univ)
    (hs : eLpNorm (dK hg k) 2 (volumeMeasure hg) + eLpNorm (K hg k) 4 (volumeMeasure hg) ^ 2 +
      eLpNorm (R hg) 2 (volumeMeasure hg) ≤ ENNReal.ofReal A) : Input hg k A := by
  refine ⟨hk,hA,?_,(le_self_add.trans le_self_add).trans hs,le_add_self.trans hs⟩
  rw [V_norm]
  exact (le_add_self.trans le_self_add).trans hs

end Curvature.Green.LogLapse
