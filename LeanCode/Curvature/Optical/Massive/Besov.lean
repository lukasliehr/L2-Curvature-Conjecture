import Curvature.Optical.Massive.Besov.Models

/-!
# Bulk Fourier bound for the differentiated inverse

Proposition `st:a16-massive:besov`. Use the same threshold as the
two slice estimates. Each block has a single bulk operator in the
specified product L² space, with the area inverse formula almost
everywhere in time. The same constant controls its action on the
included real lists.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Besov

open Sharp (X Cutoff)
attribute [local instance] InnerProductSpace.complexToReal

variable {C₀ c C K : ℝ} (χ : Cutoff)

set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem both (hC : 0 ≤ C) (hK : 0 ≤ K) (h₁ : OnSlices C₀ c C K block₁)
    (h₂ : OnSlices C₀ c C K block₂) :
    OnFamilies χ C₀ c C (total (4*C) K) block₁ entries₁ ∧
    OnFamilies χ C₀ c C (total (4*C) K) block₂ entries₂ :=
  ⟨onFamilies χ hC hK h₁ entries₁,onFamilies χ hC hK h₂ entries₂⟩

theorem uniform
    (hs : ∃ c C K : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧ 0 ≤ K ∧
      OnSlices C₀ c C K block₁ ∧ OnSlices C₀ c C K block₂) :
    ∃ c C L : ℝ, 0 < c ∧ c ≤ (2*C₀)⁻¹ ∧ 1 ≤ C ∧ 1 ≤ L ∧
      OnFamilies χ C₀ c C L block₁ entries₁ ∧ OnFamilies χ C₀ c C L block₂ entries₂ := by
  obtain ⟨c,C,K,hc,hle,hC,hK,h₁,h₂⟩ := hs
  exact ⟨c,C,total (4*C) K,hc,hle,hC,(by linarith : 1 ≤ 4*C).trans total_ge,
    both χ (zero_le_one.trans hC) hK h₁ h₂⟩

end Curvature.Optical.Massive.Besov
