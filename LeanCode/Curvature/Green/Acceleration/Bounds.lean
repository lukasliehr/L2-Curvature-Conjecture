import Curvature.Green.LogLapse.Bochner.Calculus
import Curvature.Green.LapseOrder
import Curvature.DivCurl.Recovery.Sobolev.Pairing

/-!
# Lapse normalization and the two gradient norms

For `repair:global-maximal:acceleration`, positivity permits taking
the logarithm. The upper bound from the maximum principle makes the
same pointwise logarithmic bound valid for the ordinary gradient.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.Acceleration

open Harmonic (X volumeMeasure laplacian)
open LogLapse (V K f z f_eq real_deriv)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {k : Tensor.Field X M 0 2} {n : M → ℝ} {A : ℝ}

theorem length_eq (w : M → ℝ) (x : M) :
    Real.sqrt (g x (gradient I g w x) (gradient I g w x)) = hg.differentialNorm w x := by
  change Real.sqrt (f hg w x) = _
  rw [f_eq, z, Real.sqrt_sq (hg.differentialNorm_nonneg w x)]

theorem log_identity (hn : ContMDiff I 𝓘(ℝ) ∞ n) (hp : ∀ x, 0 < n x) (x : M) :
    hg.differentialNorm n x = n x * hg.differentialNorm (Real.log ∘ n) x := by
  have he (v : TangentSpace I x) :
      mvfderiv I n x v = n x * mvfderiv I (Real.log ∘ n) x v := by
    rw [real_deriv hn x (Real.hasDerivAt_log (hp x).ne') v,
      ← mul_assoc, mul_inv_cancel₀ (hp x).ne', one_mul]
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  apply (sq_eq_sq₀ (hg.differentialNorm_nonneg _ _)
    (mul_nonneg (hp x).le (hg.differentialNorm_nonneg _ _))).mp
  rw [mul_pow, DivCurl.differentialNorm_sq hg n e,
    DivCurl.differentialNorm_sq hg (Real.log ∘ n) e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg (fun t : ℝ => t^2) (he (e.val i))).trans (mul_pow _ _ _)

theorem potential_smooth (hk : Tensor.RegularOn Initial.basis ∞ k univ) :
    ContMDiff I 𝓘(ℝ) ∞ (V hg k) := by
  unfold V K
  simp only [Bochner.tensorNorm_sq]
  exact Tensor.smooth_metricPair hg.toSmoothMetric hk hk

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem upper [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
    (hk : Tensor.RegularOn Initial.basis ∞ k univ) (hn : ContMDiff I 𝓘(ℝ) ∞ n)
    (hp : ∀ x, 0 < n x) (he : ∀ x, laplacian hg n x = V hg k x * n x)
    (hlim : ∀ ε > 0, ∃ C : Set M, IsCompact C ∧ ∀ x ∉ C, |n x - 1| < ε) :
    ∀ x, n x ≤ 1 :=
  lapse_order hg hn (potential_smooth hg hk) hp (fun _ => sq_nonneg _) he
    ((cocompact_iff n 1).mpr hlim)

private theorem essential {w : M → ℝ} (hb : ∀ x, hg.differentialNorm w x ≤ A) :
    eLpNorm (hg.differentialNorm w) ⊤ (volumeMeasure hg) ≤ ENNReal.ofReal A := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (hg.differentialNorm_nonneg w x)).trans_le (hb x)

theorem both_bounds (hn : ContMDiff I 𝓘(ℝ) ∞ n) (hp : ∀ x, 0 < n x)
    (hu : ∀ x, n x ≤ 1) (hb : ∀ x, hg.differentialNorm (Real.log ∘ n) x ≤ A) :
    eLpNorm (hg.differentialNorm (Real.log ∘ n)) ⊤ (volumeMeasure hg) ≤ ENNReal.ofReal A ∧
    eLpNorm (hg.differentialNorm n) ⊤ (volumeMeasure hg) ≤ ENNReal.ofReal A := by
  refine ⟨essential hg hb, essential hg (fun x => ?_)⟩
  rw [log_identity hg hn hp]
  exact (mul_le_of_le_one_left (hg.differentialNorm_nonneg _ _) (hu x)).trans (hb x)

end Curvature.Green.Acceleration
