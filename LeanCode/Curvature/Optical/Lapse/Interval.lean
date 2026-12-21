import Curvature.Calculus.Interval

/-!
# FTC with a continuous derivative up to the ends

Lemma 75.3 (`st:xb-109:interval-ftc`). The derivative is specified
only in the open interval. Both integrability and the identity hold
on each closed subinterval, including singletons.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Lapse

theorem interval_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b c d : ℝ} {f g : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hc : a ≤ c) (hcd : c ≤ d) (hb : d ≤ b) :
    IntegrableOn g (Icc c d) ∧ f d - f c = ∫ t in Icc c d, g t := by
  have hs := Icc_subset_Icc hc hb
  have hu := hg.mono hs
  refine ⟨hu.integrableOn_Icc,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hcd]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd (hf.mono hs)
    (fun t ht => hd t ⟨hc.trans_lt ht.1,ht.2.trans_le hb⟩)
    (hu.intervalIntegrable_of_Icc hcd)).symm

end Curvature.Optical.Lapse
