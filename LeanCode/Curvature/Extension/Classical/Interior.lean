import Curvature.Extension.Classical.Interior.Bootstrap
import Curvature.Extension.Classical.Interior.Holder

/-!
# Interior regularity from a source on one scale

Part 8, `st:classical-extension:annulus-higher`. The threshold precedes
the derivative order. The estimate uses the actual convolution, the
local nonlinear identity and the unweighted L¹ and shell L² sizes alone.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Interior

theorem annulus_higher (χ : Radial.Transition) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/4)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {R E : ℝ} {u : X → SourceValue} {v : X → CorrectionValue},
        System χ R E u v → E ≤ ε₀ →
        holderNorm shellA m α (first v) + holderNorm shellA m α (projected v) ≤
          ENNReal.ofReal (C * E) := by
  obtain ⟨ε,B,hε⟩ := exists_threshold
  refine ⟨ε,hε.positive,hε.le_one,fun m => ?_⟩
  obtain ⟨A,hA,h⟩ := hε.induction χ (m+3) Shell.core
  obtain ⟨C,hC,hc⟩ := interior_holder hα Shell.core_contains m (fun _ => A) (fun _ => hA)
  refine ⟨C+1,by positivity,?_⟩
  intro R E u v hsys he
  refine le_trans (hc hsys.correction ⟨hsys.nonneg,he.trans hε.le_one⟩
    (fun n hn => (h hsys he n hn).2) (fun x hx =>
      hε.elliptic hsys he x (subset_closure (Shell.core.subset hx)))) ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hsys.nonneg)

end Curvature.Extension.Classical.Interior
