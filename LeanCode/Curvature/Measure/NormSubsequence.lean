import Curvature.Fourier.Background.MeasureRules

/-!
# A pointwise subsequence of a norm convergent sequence

`st:xb-154:ae-subsequence`. Use the given representatives in the
convergence-in-measure theorem, including on an infinite measure space.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
namespace Curvature

theorem norm_subsequence {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → X → E} {u : X → E}
    (hf : ∀ n, MemLp (f n) p μ) (hu : MemLp u p μ)
    (ht : Tendsto (fun n => (eLpNorm (f n - u) p μ).toReal) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f (σ n) x) atTop (𝓝 (u x)) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  have he := (ENNReal.tendsto_toReal_zero_iff fun n => ((hf n).sub hu).2.ne).mp ht
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).mpr he
  exact (Fourier.convergence_representatives h (fun n => (hf n).coeFn_toLp) hu.coeFn_toLp).2

end Curvature
