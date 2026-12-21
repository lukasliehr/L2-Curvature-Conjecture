import Curvature.Einstein.State.Path

/-!
# Subtraction of the two frozen equations

For `st:fd029-3:iteration-bounds`, keep the principal part at G.
The forcing uses the second solution only through its spatial
derivatives and does not differentiate the frozen coefficients.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein.Iteration

open Reduction (E State)

def difference (G G' : Field E) (V V' Y' : Field State) : Field State :=
  fun t x => Reduction.B (G t x) (V t x) (V t x) -
    Reduction.B (G' t x) (V' t x) (V' t x) -
      ∑ j, (Reduction.P (G t x) j - Reduction.P (G' t x) j) (spatial Y' j t x)

variable {G G' : Field E} {V V' Y Y' : Field State} {t : ℝ} {x : Domain}

theorem difference_rhs (G G' : Field E) (V V' Y' : Field State) :
    difference G G' V V' Y' = rhs G V Y' - rhs G' V' Y' := by
  funext t x
  simp only [difference,rhs,sub_apply,Pi.sub_apply,Finset.sum_sub_distrib]
  abel

theorem rhs_sub (G G' : Field E) (V V' : Field State)
    (hy : DifferentiableAt ℝ (Y t) x) (hy' : DifferentiableAt ℝ (Y' t) x) :
    rhs G V Y t x - rhs G' V' Y' t x =
      difference G G' V V' Y' t x -
        ∑ j, Reduction.P (G t x) j (spatial (Y-Y') j t x) := by
  simp only [rhs,difference,spatial,Pi.sub_apply,fderiv_sub hy hy',sub_apply,
    map_sub, Finset.sum_sub_distrib]
  abel

theorem symmetric_difference (G' : Field E) (V V' : Field State)
    (hz : G t x ∈ Reduction.domain)
    (hy : DifferentiableAt ℝ (Y t) x) (hy' : DifferentiableAt ℝ (Y' t) x) :
    Reduction.A₀ (G t x) (rhs G V Y t x - rhs G' V' Y' t x) +
      (∑ j, Reduction.A (G t x) j (spatial (Y-Y') j t x)) =
        Reduction.A₀ (G t x) (difference G G' V V' Y' t x) := by
  rw [rhs_sub _ _ _ _ hy hy',map_sub,map_sum]
  simp only [Reduction.A₀_P hz,sub_add_cancel]

end Curvature.Einstein.Iteration
