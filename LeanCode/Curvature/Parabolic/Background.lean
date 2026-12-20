import Curvature.Parabolic.Background.Bochner
import Curvature.Parabolic.Background.Calculus

/-!
# Parabolic background

Remark 20.3, `st:parabolic:background` (part04.tex, lines 5054–5252).

* `Bochner` includes the norm and integration facts, dominated convergence
  and differentiation of an integrable primitive. The continuous primitive
  and its endpoint convention are in `ContinuousPrimitive`.
* `Calculus` includes contraction, operator derivatives, compactness and
  plane volumes. Below we specialize the integral of a right derivative
  to any closed subinterval of an interval with continuous derivative.
-/

open Set

namespace Curvature.Parabolic

theorem integral_continuous_derivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ} {a b : ℝ} {v w : ℝ → E}
    (hab : a ≤ b) (hI : Icc a b ⊆ I) (hv : ContinuousOn v I) (hw : ContinuousOn w I)
    (hd : ∀ t ∈ I, HasDerivWithinAt v (w t) I t) :
    (∫ x in a..b, w x) = v b - v a := by
  refine right_derivative_integral hab (hv.mono hI) ?_
    ((hw.mono hI).intervalIntegrable_of_Icc hab)
  intro x hx
  have hh := (hd x (hI (Ioo_subset_Icc_self hx))).mono hI
  exact (hh.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt

end Curvature.Parabolic
