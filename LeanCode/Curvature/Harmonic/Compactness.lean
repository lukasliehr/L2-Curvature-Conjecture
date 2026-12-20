import Curvature.Harmonic.Compactness.Identify
import Curvature.Harmonic.Compactness.Finite
import Curvature.Harmonic.SelectSamples

/-!
# Finite Euclidean approximation after rescaling

Proposition 17.52 (`sc:harmonic:compactness-theorem`). The first
subsequence determines the chart distances. Restriction to a second
subsequence preserves those distances and supplies all the metric
limits on the same labels. The finite family is then chosen on that
fixed sequence.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Compactness

local notation "I" => 𝓘(ℝ, X)
universe u

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)] [∀ j, SecondCountableTopology (M j)]
    {g : ∀ j, BilinearField I (M j)} (hg : ∀ j, IsRiemannian I (g j))
    (p : ∀ j, M j) {L : ℕ → ℝ} {ε r₀ v : ℝ}

omit [∀ j, ConnectedSpace (M j)] in
/-- The Ricci norms in the decay hypothesis are individually finite
as a consequence of compactness. -/
theorem finite_pointed_ricci (hL : ∀ j, 0 < L j)
    (hk : ∀ j ρ, 0 < ρ → ρ ≤ L j → IsCompact (closedBall (hg j) (p j) ρ)) (j : ℕ) :
    ricciSize (hg j) ((hg j).spatialBall (p j) (L j)) < ⊤ := by
  apply ricciSize_finite
  apply (hk j _ (hL j) le_rfl).of_isClosed_subset isClosed_closure
  exact closure_minimal (fun x hx => ⟨(hL j).le,hx.le⟩) (closedBall_closed _ _ _)

/-- The four pointed hypotheses give one increasing selector, one
finite family and one threshold, independently of the cutoff tests. -/
theorem compactness_theorem (he : ε ∈ Ioc (0:ℝ) LimitNotation.ε₁) (hr : 0 < r₀)
    (hv : 0 < v) (hL : ∀ j, 0 < L j) (ht : Tendsto L atTop atTop)
    (hk : ∀ j ρ, 0 < ρ → ρ ≤ L j → IsCompact (closedBall (hg j) (p j) ρ))
    (hh : ∀ j q, q ∈ (hg j).spatialBall (p j) (L j) →
      ENNReal.ofReal r₀ ≤ radius (hg j) ε q)
    (hP : Tendsto (fun j => ricciSize (hg j) ((hg j).spatialBall (p j) (L j))) atTop (𝓝 0))
    (hvol : ∀ n : ℕ, 0 < n → ∀ᶠ j in atTop,
      ENNReal.ofReal (v * (n:ℝ)^3) ≤ volumeMeasure (hg j) ((hg j).spatialBall (p j) n)) :
    ∃ (i : ℕ → ℕ), StrictMono i ∧ ∃ (B : Type) (_ : Fintype B),
      Nonempty (EuclideanData (M := fun n => M (i n)) (g := fun n => g (i n))
        (fun n => hg (i n)) (fun n => p (i n)) ε 1 (r₀/10) B) := by
  obtain ⟨A,⟨S⟩⟩ := select_samples hg p hr ⟨he.1,he.2.trans LimitNotation.ε₁_le⟩ hL ht hk hh
  obtain ⟨i,hi,Y,hY,⟨R⟩⟩ := S.realize
  obtain ⟨k,hk',G,hG⟩ := (S.subsequence hi).metric_limits
    (ht.comp hi.tendsto_atTop) (hP.comp hi.tendsto_atTop)
  have hσ := hi.comp hk'
  obtain ⟨R',χ,h₀,hχ,hT⟩ := identify (R.subsequence hk') hG hv
    (fun n hn => hσ.tendsto_atTop.eventually (hvol n hn))
  refine ⟨i ∘ k,hσ,finite_data R' h₀ hχ hG hT he.2 ?_⟩
  filter_upwards [(ht.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop 8)] with j hj
  exact hk _ 8 (by norm_num) hj

end Curvature.Harmonic
