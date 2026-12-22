import Curvature.ReferenceLapse.Low.Hessian

/-!
# Hessian energy and a scalar inequality for the lapse gradient

Lemma `st:fd154-2:lapse-gradient`. The constant `G(Λ)` is `gradientFactor Λ`. The second norm of
the Hessian gives the sixth norm of `|dn|`, hence of the regularized length `u ≤ |dn|`, and
`|du| ≤ |∇²n|`. In `Green.LogLapse` the lengths are `K = |k|`, `dK = |∇k|`, `V = |k|²`,
`R = |Ric|` and `P = |∇²n|`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Harmonic (X laplacian volumeMeasure)
open Green.LogLapse (K V dK R P continuous_P continuous_z)
open MetricWeights (Comparable)
open DivCurl.Recovery.Kato (regularize)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {n : M → ℝ} {k : Tensor.Field X M 0 2}
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (c : Diffeomorph I I M X ∞) {Λ η : ℝ}

/-- **Lemma** `st:fd154-2:lapse-gradient`. The constant depends on `Λ` only and `η = 0` is
allowed. The last inequality holds at every point. -/
theorem lapse_gradient (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ)
    (hη : η ∈ Icc (0:ℝ) 1) (hk : Tensor.RegularOn Initial.basis ∞ k univ)
    (hn : ContMDiff I ℝ₀ ∞ n) (h₀ : ∀ x, n x ∈ Icc (0:ℝ) 1)
    (he : ∀ x, laplacian hg n x = K hg k x ^ 2 * n x)
    (hR : eLpNorm (R hg) 2 (volumeMeasure hg) ≤ 1) (hK : tensorH1 hg k ≤ ENNReal.ofReal η)
    (hd : eLpNorm (hg.differentialNorm n) 2 (volumeMeasure hg) ≤ ENNReal.ofReal η) :
    1 ≤ gradientFactor Λ ∧
    eLpNorm (P hg n) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (gradientFactor Λ * η) ∧
    ∀ τ : ℝ, 0 < τ →
      let u : M → ℝ := fun x => √(hg.differentialNorm n x ^ 2 + τ ^ 2) - τ
      ContMDiff I ℝ₀ ∞ u ∧ MemLp u 6 (volumeMeasure hg) ∧
      MemLp (hg.differentialNorm u) 2 (volumeMeasure hg) ∧
      ∀ x, -laplacian hg u x ≤ R hg x * hg.differentialNorm n x + 2 * K hg k x * dK hg k x := by
  have hP := hessian_bound hg c hΛ hc hη hk hn h₀ he hR hK hd
  refine ⟨one_le_gradientFactor hΛ,hP,fun τ hτ => ?_⟩
  have H := Length.gradient hg hn
  have hu : ContMDiff I ℝ₀ ∞ (regularize (hg.differentialNorm n) τ) := H.smooth_regularize hτ
  have h₆ := (H.six c hΛ hc (.inl (hd.trans_lt ENNReal.ofReal_lt_top))).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hP.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hu,⟨hu.continuous.aestronglyMeasurable,(eLpNorm_mono fun x => ?_).trans_lt h₆⟩,
    ⟨(hg.continuous_differentialNorm (hu.of_le (by simp))).aestronglyMeasurable,
      (eLpNorm_mono fun x => ?_).trans_lt (hP.trans_lt ENNReal.ofReal_lt_top)⟩,
    regularized_upper hg hk hn h₀ he hτ⟩
  · have hr := DivCurl.Recovery.Kato.range hτ (hg.differentialNorm_nonneg n x)
    exact abs_le_abs_of_nonneg hr.1 hr.2
  · exact abs_le_abs_of_nonneg (hg.differentialNorm_nonneg _ x) (H.regularize_deriv hτ x)

end Curvature.ReferenceLapse
