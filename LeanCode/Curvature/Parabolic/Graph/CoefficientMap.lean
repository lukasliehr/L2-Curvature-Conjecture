import Curvature.Parabolic.Graph.CoefficientMap.Count
import Curvature.Parabolic.Graph.CoefficientMap.Derivative
import Curvature.Parabolic.Graph.CoefficientMap.Exterior
import Curvature.Parabolic.Graph.CoefficientMap.Family

/-!
# Uniform coefficient bounds through any mixed order

Lemma `st:fm022-2:coefficient-map`. The bound below allows every
time and height, independently of the size of the slope ball.
The sum uses the sum norm on the matrix and scalar pair.
-/

open Filter Set
open scoped ENNReal Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open Sobolev (directional indices MultiIndex)
set_option synthInstance.maxSize 512

def seminorm (f : Source → Output) (n : ℕ) (ρ : ℝ) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range (n+1), ∑ u ∈ indices 2 (n-t), ∑ v ∈ indices 3 (n-t-∑ i, u i),
    ⨆ w : Source, ⨆ _ : ‖direction w‖ ≤ ρ, ‖directional (Coefficients.axes t u v) f w‖ₑ

variable {g k : Field} {R M ρ : ℝ} {n : ℕ}

theorem uniform (h : Data R g k) (hg : deviation g ≤ 1/4) (hm : size (n+1) g k ≤ M)
    (hρ : 0 ≤ ρ) :
    seminorm (coeff ∘ J g k) n ρ ≤ ENNReal.ofReal (cost n ρ M) := by
  have hp (m : ℕ) := partitionCost_nonneg m hρ ((size_nonneg _ _ _).trans hm)
  unfold seminorm cost
  rw [← sum_orders n (fun m => partitionCost m ρ M)]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_le_sum fun t ht => ?_
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun u hu => ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun v hv => iSup_le fun w => iSup_le fun hw => ?_
        have hn : (Coefficients.axes t u v).length ≤ n := by
          rw [axes_length,← mem_orders]
          exact Finset.mem_sigma.mpr ⟨ht,Finset.mem_sigma.mpr ⟨hu,hv⟩⟩
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (word_bound h hg hm (allowed_axes t u v) hn hw)
      · exact fun _ _ => hp _
    · exact fun _ _ => Finset.sum_nonneg fun _ _ => hp _
  · exact fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp _

end Curvature.Parabolic.Graph.Coefficient
