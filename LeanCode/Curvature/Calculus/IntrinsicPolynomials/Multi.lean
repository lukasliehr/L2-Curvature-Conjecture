import Curvature.Harmonic.Exterior.Orders.Polynomial
import Curvature.Weighted.Ordered
import Curvature.Analysis.MixedProduct.Open

/-!
# Multi-index form of the coordinate products

For `st:fd190-1:intrinsic-polynomials`, record the multiplicity of
each direction in the original word. Commutation is applied to the
entire scalar factor on the open set. The normal form is chosen
before specializing to any domain, metric or second tensor.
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

structure MultiTerm where
  coeff : Coeff
  factors : List (Component × Weighted.Index)

def MultiTerm.value (m : MultiTerm) : Expression := fun g k x =>
  coefficient m.coeff g k x * (m.factors.map fun a =>
    Sobolev.directional (Sobolev.coordinateDirections a.2) (a.1.value g k) x).prod

def MultiTerm.valid (d : ℕ) (m : MultiTerm) : Prop :=
  1 ≤ m.factors.length ∧ m.factors.length ≤ d ∧
    (m.factors.map fun a => Weighted.degree a.2 + 1).sum = d

def Expansion (d : ℕ) (u : Expression) : Prop :=
  ∃ l : List MultiTerm, (∀ m ∈ l, m.valid d) ∧ ∀ {O g k}, Data O g k →
    ∀ x ∈ O, u g k x = (l.map fun m => m.value g k x).sum

def convertFactor (a : Factor) : Component × Weighted.Index :=
  (a.component,Weighted.multiplicity a.word.get)

def convertTerm (m : Term) : MultiTerm :=
  ⟨m.coeff,m.factors.map convertFactor⟩

theorem factor_eq (h : Data O g k) (hx : x ∈ O) (a : Factor) :
    a.value g k x = Sobolev.directional (Sobolev.coordinateDirections (convertFactor a).2)
      ((convertFactor a).1.value g k) x := by
  have hc : ContDiffOn ℝ ∞ (a.component.value g k) O :=
    h.factor_smooth ⟨a.component,[]⟩
  have hp := Weighted.directions_perm a.word.get
  rw [Weighted.directions,List.ofFn_get] at hp
  exact Sobolev.directional_perm h.openSet
    (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) le_rfl hp hx

theorem conversion (h : Data O g k) (hx : x ∈ O) (m : Term) :
    m.value g k x = (convertTerm m).value g k x := by
  simp only [Term.value,MultiTerm.value,convertTerm,List.map_map]
  exact congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun a _ => factor_eq h hx a))

theorem length_le (l : List Factor) : l.length ≤ (l.map Factor.degree).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,Factor.degree]
    omega

theorem normalize {u : Expression} (hu : HasExpansion d 1 u) : Expansion d u := by
  obtain ⟨l,hl,he⟩ := hu
  refine ⟨l.map convertTerm,?_,?_⟩
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hd,hN⟩ := hl t ht
    rw [← hd]
    simp only [MultiTerm.valid,convertTerm,List.length_map,List.map_map,Function.comp_def,
      convertFactor,Weighted.degree_multiplicity]
    exact ⟨hN,length_le _,rfl⟩
  · intro O g k h x hx
    rw [he h hx,total,List.map_map]
    exact congrArg List.sum (List.map_congr_left fun m _ => conversion h hx m)

end Curvature.Calculus.IntrinsicPolynomials
