import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Real phase exponential

Lemma 61.2, `st:xb-083:phase-exp`. The real parameter uses the
positive sign in the phase. The derivative has unit length.
-/

open Set
noncomputable section

namespace Curvature.Initial.PhaseExponential

def e (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)

theorem derivative (t : ℝ) : HasDerivAt e (Complex.I * e t) t := by
  unfold e
  simpa only [Complex.ofReal_one,one_mul,mul_comm (Complex.exp _) Complex.I] using
    (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp)

theorem bound (a b : ℝ) : ‖e a - e b‖ ≤ |a-b| := by
  have hd (t : ℝ) : ‖Complex.I * e t‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_I,e,Complex.norm_exp_ofReal_mul_I,one_mul]
  simpa only [one_mul,Real.norm_eq_abs] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := e) (f' := fun t => Complex.I * e t)
      (fun t _ => (derivative t).hasDerivWithinAt) (fun t _ => hd t) (mem_univ b) (mem_univ a)

end Curvature.Initial.PhaseExponential
