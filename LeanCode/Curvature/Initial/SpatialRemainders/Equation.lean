import Curvature.Initial.SpatialRemainders.Principal

/-!
# Differentiating the equation and collecting the drift

Lemma 72.20, `st:fd096-2:spatial-remainders`. The two contributions
to the drift use precisely the same slope slot. Commute time with
the ordered spatial word only on the open equation domain.
-/

open Filter Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SpatialRemainders
open Parabolic.Interior (Event D dt)
open Parabolic.Interior.Mixed (jet smooth spatial commute first_eq second_eq)
open Parabolic.Interior
open Parabolic.Graph (Plane)
open RicciCoordinates (Mat coord)

abbrev MatrixCoef := Source → Mat 2
def entry (A : MatrixCoef) (i j : Fin 2) (z : Source) := A z i j

namespace Graph
variable (p : Graph) (A : MatrixCoef) (F : Coef)

def matrix := A ∘ p.graph

def V (x : Event) : Plane := WithLp.toLp 2 fun a =>
  (∑ i, ∑ j, p.eval (der (P a) (entry A i j)) x * D (D p.r) x i j) + p.eval (der (P a) F) x

def term (i j : Fin 2) (x : Event) := p.eval (entry A i j) x * p.second i j x

structure Equation : Prop where
  matrix : ContDiffOn ℝ ∞ A p.O
  source : ContDiffOn ℝ ∞ F p.O
  equation : ∀ x ∈ p.Ω, dt p.r x =
    (∑ i, ∑ j, p.matrix A x i j * D (D p.r) x i j) + p.eval F x

namespace Equation
variable {p A F} (h : p.Equation A F) {x : Event}
include h

theorem entry_smooth (i j : Fin 2) : ContDiffOn ℝ ∞ (entry A i j) p.O :=
  (coord i j).contDiff.comp_contDiffOn h.matrix

theorem term_smooth (i j : Fin 2) : ContDiffOn ℝ ∞ (p.term A i j) p.Ω :=
  (p.eval_smooth (h.entry_smooth i j)).mul (p.second_smooth i j)

theorem expanded : EqOn (jet [none] p.r)
    (fun y => (∑ i, ∑ j, p.term A i j y) + p.eval F y) p.Ω := by
  intro y hy
  refine (h.equation y hy).trans ?_
  simp only [second_eq p.opened p.smooth hy]
  rfl

theorem differentiate (l : Word) (hx : x ∈ p.Ω) :
    dt (J l p.r) x =
      (∑ i, ∑ j, J l (p.term A i j) x) + J l (p.eval F) x := by
  have hs (i) : ContDiffOn ℝ ∞ (fun y => ∑ j, p.term A i j y) p.Ω :=
    ContDiffOn.sum fun j _ => h.term_smooth i j
  have hs' : ContDiffOn ℝ ∞ (fun y => ∑ i, ∑ j, p.term A i j y) p.Ω :=
    ContDiffOn.sum fun i _ => hs i
  change jet [none] (jet (spatial l) p.r) x = _
  rw [commute p.opened p.smooth [none] (spatial l) hx,Mixed.congr p.opened h.expanded _ hx]
  simp only [Mixed.add p.opened hs' (p.eval_smooth h.source) (spatial l) hx,
    Mixed.sum (fun i y => ∑ j, p.term A i j y) p.opened hs (spatial l) hx,
    fun i => Mixed.sum (p.term A i) p.opened (h.term_smooth i) (spatial l) hx]

end Equation
end Graph

namespace Point
variable {m : ℕ} {K L : ℝ} (p : Point m K L)

structure Tests (A : MatrixCoef) (F : Coef) : Prop where
  matrix : ∀ i j, Good (p.graph p.x) m L (entry A i j)
  source : Good (p.graph p.x) m L F
  pure : Pure (p.graph p.x) m (L * p.η) F

theorem drift (A : MatrixCoef) (F : Coef) (l : Word) :
    (∑ a, p.V A F p.x a • D (J l p.r) p.x a) =
      (∑ i, ∑ j, p.lead (entry A i j) l * p.second i j p.x) + p.lead F l := by
  have he (a : Fin 2) : D (J l p.r) p.x a = J l (p.first a) p.x :=
    (first_eq p.opened (smooth p.opened p.smooth _) p.inside a).trans
      (commute p.opened p.smooth [some a] (spatial l) p.inside)
  simp only [he,Graph.V,PiLp.toLp_apply,second_eq p.opened p.smooth p.inside,
    smul_eq_mul,lead,Graph.second,Fin.sum_univ_two]
  ring

theorem principal_eq (A : MatrixCoef) (l : Word) (i j : Fin 2) :
    p.matrix A p.x i j • D (D (J l p.r)) p.x i j =
      p.eval (entry A i j) p.x * J l (p.second i j) p.x := by
  rw [second_eq p.opened (smooth p.opened p.smooth _) p.inside,
    J,commute p.opened p.smooth [some i,some j] (spatial l) p.inside]
  rfl

theorem residual {A : MatrixCoef} {F : Coef} (h : p.Equation A F) (l : Word) :
    Parabolic.Interior.L (p.matrix A) (p.V A F) (J l p.r) p.x =
      (∑ i, ∑ j, (J l (p.term A i j) p.x -
        p.eval (entry A i j) p.x * J l (p.second i j) p.x -
        p.lead (entry A i j) l * p.second i j p.x)) +
        (J l (p.eval F) p.x - p.lead F l) := by
  rw [Parabolic.Interior.L,h.differentiate l p.inside,p.drift]
  simp only [p.principal_eq,Finset.sum_sub_distrib]
  ring

private theorem abs_pair {u : Fin 2 → ℝ} {a : ℝ} (h : ∀ i, |u i| ≤ a) : |∑ i, u i| ≤ 2*a := by
  rw [Fin.sum_univ_two,two_mul]
  exact (abs_add_le ..).trans (add_le_add (h 0) (h 1))

theorem estimate {A : MatrixCoef} {F : Coef} (h : p.Equation A F) (t : p.Tests A F)
    (l : Word) (hl : 0 < l.length) (hm : l.length ≤ m) :
    |Parabolic.Interior.L (p.matrix A) (p.V A F) (J l p.r) p.x| ≤
      totalCost m K L * target m p.η p.H p.Z l.length := by
  rw [p.residual h]
  have hs := p.forcing h.source t.source t.pure l hl hm
  have hp := abs_pair fun i => abs_pair fun j =>
    p.principal (h.entry_smooth i j) (t.matrix i j) i j l hl hm
  exact (abs_add_le ..).trans ((add_le_add hp hs).trans_eq (by unfold totalCost; ring))

end Point
end Curvature.Initial.SpatialRemainders
