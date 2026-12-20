import Curvature.DivCurl.Integrability
import Curvature.DivCurl.Compact

/-!
# Testing the current by a squared cutoff

Corollary 135.9, `lem:divcurl:spacetime`. Assume the two pointwise
estimates for the current and its divergence. The compact test may have
either sign. The estimates use the metric dual norm for its differential.
-/

open Filter MeasureTheory Module Set Manifold Bundle
open scoped ENNReal Manifold ContDiff Topology

namespace Curvature.DivCurl

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {g : BilinearField 𝓘(ℝ, E) M}
    (hg : IsRiemannian 𝓘(ℝ, E) g)
local notation "I" => 𝓘(ℝ, E)

theorem differential_bound (ψ : M → ℝ) (p : M) (v : TangentSpace I p) :
    |mvfderiv I ψ p v| ≤ hg.differentialNorm ψ p * Real.sqrt (g p v v) := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  have h := (mfderiv I 𝓘(ℝ) ψ p).le_opNorm v
  rw [norm_tangentSpace_vectorSpace, hg.tangent_norm, Real.norm_eq_abs] at h
  exact h

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {ψ K G R : M → ℝ}

theorem compact_estimate_of_current (hK : Continuous K) (hG : Continuous G) (hR : Continuous R)
    {V : ∀ p : M, TangentSpace I p} (hV : ContMDiff I (I).tangent 1 (T% V))
    (hnorm : ∀ p, Real.sqrt (g p (V p) (V p)) ≤ K p * G p)
    (hdiv : ∀ p, G p ^ 2 + 1 / 2 * K p ^ 4 ≤ hg.divergence V p + 5 / 8 * R p ^ 2)
    (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hc : HasCompactSupport ψ) :
    CompactEstimate (X := hg.spatialSpace b) (hg.spatialVolume b) K G R ψ
      (hg.differentialNorm ψ) := by
  obtain ⟨hg', hk', hr', hd'⟩ := compact_weighted_fields hg b hK hG hR hψ hc
  obtain ⟨hiD, hiJ, he⟩ := square_test_parts hg b hV hψ hc
  refine compact_estimate_of_parts hg' hk' hr' hd' hiD hiJ he ?_ ?_
  · intro p
    have h := mul_le_mul_of_nonneg_left (hdiv p) (sq_nonneg (ψ p))
    linarith
  · intro p
    rw [abs_mul]
    have h := (differential_bound hg ψ p (V p)).trans
      (mul_le_mul_of_nonneg_left (hnorm p) (hg.differentialNorm_nonneg ψ p))
    calc
      _ ≤ |ψ p| * (hg.differentialNorm ψ p * (K p * G p)) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ |ψ p| * |hg.differentialNorm ψ p * (K p * G p)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
      _ = _ := by simp only [abs_mul]; ring

end Curvature.DivCurl
