import Curvature.Calculus.IntrinsicPolynomials.Jets
import Curvature.Harmonic.Exterior.Orders.Principal

/-!
# Intrinsic derivative polynomials in a Cartesian chart

Lemma `st:fd190-1:intrinsic-polynomials`. The two finite lists for
the chosen entries of the jets are uniform over all admissible open
domains and smooth fields. Each list uses canonical multi-indices
and has exact weighted degree a+2.
-/

open Filter Module Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Calculus.IntrinsicPolynomials

open ProductDerivative (Index X Field Coeff Word Factor Component Expression Term HasExpansion
  Data coefficient step ordered total)
open Harmonic.ExteriorChart.Orders (Base covariant covariant_expansion connection_expansion
  correction connection finite_sum sub)
open RicciCoordinates (axis part field)
open Chart (covJet covTwo christoffel)

variable {O : Set X} {g k : Field} {x : X} {d : ℕ}

open Harmonic.ExteriorChart.Orders (secondBase second_expansion)

def ricciJet (a : ℕ) (I : Fin (2+a) → Index) : Expression := fun g _ x =>
  covJet (christoffel (field g)) (covTwo (E := X) ∘ Chart.ricci (field g)) a x (axis ∘ I)

def secondJet (a : ℕ) (I : Fin (2+(a+1)) → Index) : Expression := fun g k x =>
  covJet (christoffel (field g)) (covTwo (E := X) ∘ field k) (a+1) x (axis ∘ I)

theorem ricci_ordered (a : ℕ) (I : Fin (2+a) → Index) :
    HasExpansion (a+2) 1 (ricciJet a I) := by
  rw [Nat.add_comm a 2]
  refine (covariant_expansion ricci_expansion a I).congr ?_
  intro O g k h x hx
  have hh := RicciCoordinates.chart_metric (metric h) h.metric
  have hs := (covTwo (E := X)).contDiff.comp_contDiffOn hh.smooth_ricci
  exact (jets h ricciEntry _ hs (fun i j _ hy =>
    RicciCoordinates.ricci_chart (metric h) h.metric hy i j) a I hx).symm

theorem second_ordered (a : ℕ) (I : Fin (2+(a+1)) → Index) :
    HasExpansion (a+2) 1 (secondJet a I) := by
  rw [show a+2 = 1+(a+1) by omega]
  refine (covariant_expansion second_expansion (a+1) I).congr ?_
  intro O g k h x hx
  have hs := (covTwo (E := X)).contDiff.comp_contDiffOn (RicciCoordinates.field_regular h.second)
  exact (jets h secondBase _ hs (fun i j _ _ =>
    (RicciCoordinates.form_axis _ i j).symm) (a+1) I hx).symm

theorem intrinsic_polynomials (a : ℕ) (I : Fin (2+a) → Index) (J : Fin (2+(a+1)) → Index) :
    Expansion (a+2) (ricciJet a I) ∧ Expansion (a+2) (secondJet a J) :=
  ⟨normalize (ricci_ordered a I),normalize (second_ordered a J)⟩

end Curvature.Calculus.IntrinsicPolynomials
