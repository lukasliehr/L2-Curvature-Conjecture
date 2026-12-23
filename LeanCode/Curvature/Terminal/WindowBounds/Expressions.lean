import Curvature.Terminal.Conversion.Mixed
import Curvature.Terminal.WindowBounds.Tame

/-!
# Polynomial expressions in the coefficients of a family of windows

For `st:fm198-1:coordinate-curvature`. Let g and k be the arrays of a family of windows, with g and
`g⁻¹` controlled in the bounded classes and `D_xg`, k controlled in the Sobolev classes. A sum of
products with at least one derivative factor, whose coefficients are entries of g and polynomials
in the entries of `g⁻¹`, is controlled in all spaces `C^r(I;H^m(dx))`.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Windows

open Bel (ChartPoint)
open Calculus.ProductDerivative
open Conversion (Mixed)
open LowReference (spacePartial window)

variable {ι : Type*} (w : Windows ι)

/-- The hypotheses for the arrays `g` and `k` of the family. -/
structure Arrays (g k : ι → ℝ → Field) : Prop where
  metric : ∀ a b, w.TameC fun i z => g i z.1 z.2 a b
  inverse : ∀ a b, w.TameC fun i z => (g i z.1 z.2)⁻¹ a b
  gradient : ∀ p a b, w.TameH fun i => spacePartial p fun z => g i z.1 z.2 a b
  second : ∀ a b, w.TameH fun i z => k i z.1 z.2 a b
  data : ∀ i, ∀ t ∈ Icc (w.left i) (w.right i), Data univ (g i t) (k i t)

variable {w} {g k : ι → ℝ → Field}

namespace Arrays

variable (h : w.Arrays g k)
include h

/-- The value of an expression on the family. -/
theorem factor (a : Factor) : w.TameH fun i z => a.value (g i z.1) (k i z.1) z.2 := by
  obtain ⟨c,l⟩ := a
  induction l with
  | nil =>
    cases c with
    | metric p a b =>
      refine (h.gradient p a b).congr fun i z hz => ?_
      have hD := h.data i z.1 hz.1
      exact (RicciCoordinates.part_coord ((hD.metric.contDiffAt
        Filter.univ_mem).differentiableAt (by simp)) p a b).symm
    | second a b => exact h.second a b
  | cons p l ih => exact ih.space p

theorem coefficient_class (c : Coeff) :
    w.TameC fun i z => coefficient c (g i z.1) (k i z.1) z.2 := by
  simp only [coefficient]
  induction c using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact TameC.const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (h.inverse i.1 i.2)

theorem factors {l : List Factor} (hl : l ≠ []) :
    w.TameH fun i z => (l.map fun a => a.value (g i z.1) (k i z.1) z.2).prod := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons]
    rcases eq_or_ne l [] with rfl | hl'
    · simpa only [List.map_nil,List.prod_nil,mul_one] using h.factor a
    · exact TameH.mul (h.factor a).toC (ih hl')

theorem terms {l : List Term} (hl : ∀ m ∈ l, m.factors ≠ []) :
    w.TameH fun i z => total l (g i z.1) (k i z.1) z.2 := by
  induction l with
  | nil => exact TameH.zero
  | cons m l ih =>
    refine (TameH.add (TameH.mul (h.coefficient_class m.coeff)
      (h.factors (hl m List.mem_cons_self))) (ih fun m' hm => hl m' (List.mem_cons_of_mem _ hm)))
        |>.congr fun i z _ => ?_
    exact congrFun (total_cons m l (g i z.1) (k i z.1)) z.2

/-- An expression with at least one factor in every term is controlled in the Sobolev classes. -/
theorem expression {d N : ℕ} {u : Expression} (hu : Mixed d N u) (hN : 1 ≤ N) :
    w.TameH fun i z => u (g i z.1) (k i z.1) z.2 := by
  induction hu with
  | base hu =>
    obtain ⟨l,hl,he⟩ := hu
    exact (h.terms (l := l) fun m hm h₀ => by
      have := (hl m hm).2
      rw [h₀,List.length_nil] at this
      omega).congr fun i z hz => he (h.data i z.1 hz.1) (mem_univ z.2)
  | metric a b _ ih => exact TameH.mul (h.metric a b) ih
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | congr _ he ih => exact ih.congr fun i z hz => he (h.data i z.1 hz.1) (mem_univ z.2)

end Arrays
end Curvature.Terminal.Windows
