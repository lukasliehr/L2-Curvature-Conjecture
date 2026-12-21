import Curvature.Sharp.Resolution
import Curvature.Sharp.SquareSum.Real

/-!
# The plane square-sum equivalence

Lemma 23.7 (`st:sharp-a:square-sum-lemma`). The constants are
uniform in the target dimension. All orders use the same common
Fourier representative, with extended values for functions
outside the comparison space.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Sobolev (Complexified embedL2)

variable (C : Cutoff) (s : ℝ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem realProject_square_sum (u : L2Class 2 E) :
    let a := hSize s (𝓕 (embedL2 u) : L2Class 2 (Complexified E))
    let S := ∑' j, ENNReal.ofReal (scale j ^ (2*s)) * ‖realProject C j u‖ₑ ^ 2
    ENNReal.ofReal (1/2 * (14:ℝ) ^ (-2*|s|)) * a ^ 2 ≤ S ∧
    S ≤ ENNReal.ofReal ((14:ℝ) ^ (2*|s|)) * a ^ 2 := by
  have he (j : ℕ) : ‖project C j (embedL2 u)‖ₑ = ‖realProject C j u‖ₑ := by
    rw [← embed_realProject,← ofReal_norm,← ofReal_norm,Sobolev.norm_embedL2]
  simpa only [he] using project_square_sum C s (embedL2 u)

theorem realProject_sum_norm (A : Finset ℕ) (u : L2Class 2 E) :
    ‖∑ j ∈ A, realProject C j u‖ ≤ ‖u‖ := by
  rw [← Sobolev.norm_embedL2 (∑ j ∈ A, realProject C j u),map_sum]
  simp only [embed_realProject]
  exact (project_sum_norm C A (embedL2 u)).trans_eq (Sobolev.norm_embedL2 u)

end Curvature.Sharp
