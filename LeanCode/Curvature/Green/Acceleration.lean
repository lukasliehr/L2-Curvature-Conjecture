import Curvature.Green.Acceleration.Bounds
import Curvature.Green.LogLapse

/-!
# Acceleration of the given normal

Lemma `repair:global-maximal:acceleration`. The pointwise logarithmic
estimate at every centre supplies both essential bounds with the
same numerical constant, even at zero curvature budget.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure laplacian)
open LogLapse (K dK R V lapseCost)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [ConnectedSpace M] [NoncompactSpace M] {g : BilinearField I M}
    {k : Tensor.Field X M 0 2} {n : M → ℝ} {K₀ v : ℝ}

theorem acceleration (hg : IsRiemannian I g) (hK : 0 ≤ K₀) (hv : 0 < v)
    (hc : hg.LengthComplete) (hvol : ENNReal.ofReal v ≤ volumeRadius hg 1)
    (hk : Tensor.RegularOn Initial.basis ∞ k univ)
    (hs : eLpNorm (dK hg k) 2 (volumeMeasure hg) + eLpNorm (K hg k) 4 (volumeMeasure hg)^2 +
      eLpNorm (R hg) 2 (volumeMeasure hg) ≤ ENNReal.ofReal (11*K₀))
    (hn : ContMDiff I 𝓘(ℝ) ∞ n) (hp : ∀ x, 0 < n x)
    (he : ∀ x, laplacian hg n x = V hg k x * n x)
    (hlim : ∀ ε > 0, ∃ C : Set M, IsCompact C ∧ ∀ x ∉ C, |n x - 1| < ε) :
    (∀ x, n x ∈ Ioc (0:ℝ) 1) ∧
    (∀ x, hg.differentialNorm (Real.log ∘ n) x ≤ lapseCost K₀ hv) ∧
    eLpNorm (hg.differentialNorm (Real.log ∘ n)) ⊤ (volumeMeasure hg) ≤
      ENNReal.ofReal (lapseCost K₀ hv) ∧
    eLpNorm (hg.differentialNorm n) ⊤ (volumeMeasure hg) ≤ ENNReal.ofReal (lapseCost K₀ hv) := by
  have hu := Acceleration.upper hg hk hn hp he hlim
  have hb := LogLapse.pointwise_bound hg hK hv hc hvol hk hs hn hp he
  exact ⟨fun x => ⟨hp x, hu x⟩, hb, Acceleration.both_bounds hg hn hp hu hb⟩

end Curvature.Green
