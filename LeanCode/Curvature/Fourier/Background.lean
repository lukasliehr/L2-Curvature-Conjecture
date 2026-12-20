import Curvature.Fourier.Background.Calculus
import Curvature.Fourier.Background.Cutoff
import Curvature.Fourier.Background.MeasureRules
import Curvature.Fourier.Background.Sobolev
import Curvature.Measure.Affine
import Curvature.Measure.CompletedProducts
import Curvature.Measure.Polar
import Curvature.Optical.Background
import Curvature.Sobolev.Operators
import Curvature.Sobolev.Representatives

/-!
# Fourier background

Remark 4.3 (`st:fourier:background`). The correspondence for the twelve
items, including the shared results imported above, is recorded in
`docs/fourier-background.md`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Curvature.Fourier

variable {X B : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup B]

/-- A single subsequence of classes works for every choice of representatives.
The conull set for the convergence may depend on that choice. -/
theorem common_subsequence {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → Lp B p μ} {v : Lp B p μ} (h : Tendsto u atTop (𝓝 v)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
    ∀ (f : ℕ → X → B) (g : X → B), (∀ n, ⇑(u n) =ᵐ[μ] f n) → ⇑v =ᵐ[μ] g →
      ∀ᵐ x ∂μ, Tendsto (fun n => f (s n) x) atTop (𝓝 (g x)) := by
  obtain ⟨s, hs, ht⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨s, hs, fun f g hf hg => ?_⟩
  filter_upwards [ht, ae_all_iff.mpr hf, hg] with x hx hfx hgx
  rw [← hgx]
  exact hx.congr' (.of_forall fun n => hfx (s n))

/-- The simple-function approximation in item (8) permits a positive
extended tolerance, even before the finite-fibre conclusion is imposed. -/
theorem simple_approximation {p : ℝ≥0∞} {f : X → B} (hf : MemLp f p μ)
    (hp : p < ∞) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ s : SimpleFunc X B, eLpNorm (f - ⇑s) p μ < ε ∧ MemLp s p μ :=
  hf.exists_simpleFunc_eLpNorm_sub_lt hp.ne he.ne'

theorem product_borel (m n : ℕ) :
    BorelSpace (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ∧
      BorelSpace (ℝ × EuclideanSpace ℝ (Fin n)) := ⟨inferInstance, inferInstance⟩

end Curvature.Fourier
