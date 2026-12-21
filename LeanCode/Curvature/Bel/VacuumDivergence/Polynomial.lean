import Curvature.Bel.VacuumDivergence.Expression

/-!
# Differentiating the Maxwell polynomial

For `sc:bel:vacuum-divergence`, use the complete expression with both
inverse metric indices until after differentiation. The metric and its
inverse are stationary to first order in the chosen moving frame.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Bel.VacuumDivergence

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {g H : E → Mat} {F G : E → Components}

theorem smooth_expression
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) U)
    (hf : ∀ a b c d, ContDiffOn ℝ ∞ (fun x => F x a b c d) U)
    (hk : ∀ a b c d, ContDiffOn ℝ ∞ (fun x => G x a b c d) U) (a b c d : Slot) :
    ContDiffOn ℝ ∞ (fun x => expression (g x) (H x) (F x) (G x) a b c d) U := by
  have hp (u v w z) :
      ContDiffOn ℝ ∞ (fun x => paired (H x) (F x) (G x) u v w z) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ContDiffOn.sum fun r _ => ContDiffOn.sum fun s _ =>
        ((hh i r).mul (hh j s)).mul ((hf u i w j).mul (hk v r z s))
  exact ((hp a b c d).add (hp a b d c)).sub
    ((contDiffOn_const.mul (hg a b)).mul (ContDiffOn.sum fun i _ =>
      ContDiffOn.sum fun j _ => (hh i j).mul (hp i j c d)))

end Smooth

section Derivative

variable {g H : ℝ → Mat} {F G : ℝ → Components} {dF dG : Components}

theorem paired_derivative
    (hh : ∀ i j, HasDerivAt (fun x => H x i j) 0 0)
    (hf : ∀ a b c d, HasDerivAt (fun x => F x a b c d) (dF a b c d) 0)
    (hk : ∀ a b c d, HasDerivAt (fun x => G x a b c d) (dG a b c d) 0)
    (a b c d : Slot) :
    HasDerivAt (fun x => paired (H x) (F x) (G x) a b c d)
      (paired (H 0) dF (G 0) a b c d + paired (H 0) (F 0) dG a b c d) 0 := by
  simp only [paired,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ => ?_
  simpa only [zero_mul,mul_zero,zero_add,mul_add] using!
    ((hh i r).mul (hh j s)).mul ((hf a i c j).mul (hk b r d s))

theorem expression_derivative
    (hg : ∀ i j, HasDerivAt (fun x => g x i j) 0 0)
    (hh : ∀ i j, HasDerivAt (fun x => H x i j) 0 0)
    (hf : ∀ a b c d, HasDerivAt (fun x => F x a b c d) (dF a b c d) 0)
    (hk : ∀ a b c d, HasDerivAt (fun x => G x a b c d) (dG a b c d) 0)
    (a b c d : Slot) :
    HasDerivAt (fun x => expression (g x) (H x) (F x) (G x) a b c d)
      (expression (g 0) (H 0) dF (G 0) a b c d +
        expression (g 0) (H 0) (F 0) dG a b c d) 0 := by
  let P (x : ℝ) := paired (H x) (F x) (G x)
  let A := paired (H 0) dF (G 0)
  let B := paired (H 0) (F 0) dG
  have hp (i j k l) : HasDerivAt (fun x => P x i j k l) (A i j k l + B i j k l) 0 :=
    paired_derivative hh hf hk i j k l
  have ht : HasDerivAt (fun x => ∑ i, ∑ j, H x i j * P x i j c d)
      (∑ i, ∑ j, H 0 i j * (A i j c d + B i j c d)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    simpa only [zero_mul,zero_add] using! (hh i j).mul (hp i j c d)
  have he := ((hp a b c d).add (hp a b d c)).sub (((hg a b).const_mul (1/2 : ℝ)).mul ht)
  change HasDerivAt (fun x => correct (g x) (H x) (P x) a b c d)
    (correct (g 0) (H 0) A a b c d + correct (g 0) (H 0) B a b c d) 0
  simp only [mul_zero,zero_mul,zero_add,mul_add,Finset.sum_add_distrib] at he
  convert! he using 1
  unfold correct
  ring

end Derivative
end Curvature.Bel.VacuumDivergence
