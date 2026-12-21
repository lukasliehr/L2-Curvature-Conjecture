import Curvature.Calculus.MatrixBounds
import Curvature.Calculus.DirectionalProduct
import Curvature.Geometry.RicciCoordinates.Basic
import Curvature.Sobolev.Directional
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial coefficients and ordered factors

In `st:fd190-1:product-derivative` an expansion is one finite list
valid for all open sets and all admissible fields. A list retains
multiplicities, even when two components and their words coincide.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ProductDerivative

open RicciCoordinates (Mat part axis)

abbrev Index := Fin 3
abbrev X := RicciCoordinates.X 3
abbrev Field := X → Mat 3
abbrev Word := List Index
abbrev Coeff := MvPolynomial (Index × Index) ℝ
abbrev Expression := Field → Field → X → ℝ

structure Data (O : Set X) (g k : Field) : Prop where
  openSet : IsOpen O
  metric : ContDiffOn ℝ ∞ g O
  second : ContDiffOn ℝ ∞ k O
  positive : ∀ x ∈ O, (g x).PosDef

inductive Component where
  | metric (i a b : Index)
  | second (a b : Index)

def Component.value : Component → Expression
  | .metric i a b => fun g _ x => part i g x a b
  | .second a b => fun _ k x => k x a b

def ordered (J : Word) (f : X → ℝ) : X → ℝ := Sobolev.directional (J.map axis) f

@[simp] theorem ordered_nil (f : X → ℝ) : ordered [] f = f := rfl
@[simp] theorem ordered_cons (i : Index) (J : Word) (f : X → ℝ) :
    ordered (i::J) f = part i (ordered J f) := rfl

structure Factor where
  component : Component
  word : Word

def Factor.value (a : Factor) : Expression := fun g k => ordered a.word (a.component.value g k)

def Factor.degree (a : Factor) := a.word.length + 1

def Factor.prefix (i : Index) (a : Factor) : Factor := ⟨a.component,i::a.word⟩

def coefficient (c : Coeff) : Expression :=
  fun g _ x => MvPolynomial.eval (fun p : Index × Index => (g x)⁻¹ p.1 p.2) c

structure Term where
  coeff : Coeff
  factors : List Factor

def Term.value (m : Term) : Expression :=
  fun g k x => coefficient m.coeff g k x * (m.factors.map fun a => a.value g k x).prod

def Term.degree (m : Term) : ℕ := (m.factors.map Factor.degree).sum

def total (l : List Term) : Expression :=
  fun g k x => (l.map fun m => m.value g k x).sum

/-- The factor constraint is a lower bound. The degree is exact. -/
def HasExpansion (d N : ℕ) (u : Expression) : Prop :=
  ∃ l : List Term, (∀ m ∈ l, m.degree = d ∧ N ≤ m.factors.length) ∧
    ∀ {O g k}, Data O g k → EqOn (u g k) (total l g k) O

variable {O : Set X} {g k : Field} {x : X} {d N : ℕ} {u v : Expression}

theorem Data.inverse (h : Data O g k) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) O :=
  MatrixBounds.smooth_inverse h.metric (fun _ hx => (h.positive _ hx).det_pos.ne')

theorem Data.inverse_part (h : Data O g k) (hx : x ∈ O) (i a b : Index) :
    part i (fun y => (g y)⁻¹ a b) x =
      ∑ q, ∑ p, (-(g x)⁻¹ a p * (g x)⁻¹ q b) * part i g x p q := by
  have hd := (h.inverse.contDiffAt (h.openSet.mem_nhds hx)).differentiableAt (by simp)
  have hg := (h.metric.contDiffAt (h.openSet.mem_nhds hx)).differentiableAt (by simp)
  erw [RicciCoordinates.part_coord hd,part,
    MatrixBounds.inverse_derivative hg (h.positive _ hx).det_pos.ne',Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [Matrix.neg_apply]; exact mul_right_comm _ _ _

theorem Data.coefficient_smooth (h : Data O g k) (c : Coeff) :
    ContDiffOn ℝ ∞ (coefficient c g k) O := by
  unfold coefficient
  induction c using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (contDiffOn_const (𝕜 := ℝ) (s := O) (n := ∞) (c := a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul,MvPolynomial.eval_X] using
      hp.mul (RicciCoordinates.coord_regular h.inverse i.1 i.2)

theorem Data.factor_smooth (h : Data O g k) (a : Factor) :
    ContDiffOn ℝ ∞ (a.value g k) O := by
  have hc : ContDiffOn ℝ ∞ (a.component.value g k) O := by
    cases a.component with
    | metric i j l =>
      exact RicciCoordinates.coord_regular
        ((h.metric.fderiv_of_isOpen h.openSet (m := ∞) (by simp)).clm_apply
          (contDiffOn_const (c := axis i))) j l
    | second i j => exact RicciCoordinates.coord_regular h.second i j
  unfold Factor.value
  induction a.word with
  | nil => exact hc
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen h.openSet (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem cons_value (c : Coeff) (a : Factor) (l : List Factor) (g k : Field) :
    Term.value ⟨c,a::l⟩ g k = a.value g k * Term.value ⟨c,l⟩ g k := by
  funext x
  simp only [Term.value,List.map_cons,List.prod_cons,Pi.mul_apply]
  ring

@[simp] theorem nil_value (c : Coeff) (g k : Field) :
    Term.value ⟨c,[]⟩ g k = coefficient c g k := by
  funext x
  simp [Term.value]

theorem Data.term_smooth (h : Data O g k) (m : Term) :
    ContDiffOn ℝ ∞ (m.value g k) O := by
  obtain ⟨c,l⟩ := m
  induction l with
  | nil => rw [nil_value]; exact h.coefficient_smooth c
  | cons a l ih => rw [cons_value]; exact (h.factor_smooth a).mul ih

theorem total_cons (m : Term) (l : List Term) (g k : Field) :
    total (m::l) g k = m.value g k + total l g k := by
  funext x
  simp [total]

theorem Data.total_smooth (h : Data O g k) (l : List Term) :
    ContDiffOn ℝ ∞ (total l g k) O := by
  induction l with
  | nil => exact contDiffOn_const (c := (0:ℝ))
  | cons m l ih => rw [total_cons]; exact (h.term_smooth m).add ih

end Curvature.Calculus.ProductDerivative
