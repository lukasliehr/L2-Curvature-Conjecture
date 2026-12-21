import Curvature.Wave.System.Basic
import Curvature.LinearAlgebra.OrderedSpectrum

/-!
# Coordinate metrics and the coordinate wave equation

Definition 18.10 (`st:wave:wave-setting`). A chart domain is either open
or relatively open in a specified closed slab of positive time length.
On the slab use the recursive continuous partials from Definition 18.5,
including their one-sided time derivatives at both ends.
-/

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator ContDiff Topology Real
noncomputable section

namespace Curvature.Wave

/-- An open coordinate domain or a relatively open domain in a slab. -/
structure CoordinateDomain (d : ℕ) where
  positive : 0 < d
  carrier : Set (Point d)
  cap : Option ℝ
  regular : match cap with
    | none => IsOpen carrier
    | some T => 0 < T ∧ RelOpen T carrier

variable {d m : ℕ}

namespace CoordinateDomain

variable (O : CoordinateDomain d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasOrder (k : ℕ) (f : Point d → E) : Prop :=
  match O.cap with
  | none => ContDiffOn ℝ k f O.carrier
  | some T => RegularOrder T O.carrier k f

def Smooth (f : Point d → E) : Prop := ∀ k, O.HasOrder k f

theorem smooth_continuous {f : Point d → E} (h : O.Smooth f) :
    ContinuousOn f O.carrier := by
  have hc := h 0
  unfold HasOrder at hc
  cases he : O.cap <;> rw [he] at hc
  · exact hc.continuousOn
  · exact hc

/-- Time is coordinate zero. Spatial indices enter with `Fin.succ`. -/
def derivative (i : Fin (d+1)) (f : Point d → E) : Point d → E :=
  Fin.cases (match O.cap with
    | none => fun p => deriv (fun s => f (s,p.2)) p.1
    | some T => dt T f) (fun j => dx f j) i

theorem derivative_zero {T : ℝ} (h : O.cap = some T) (f : Point d → E) :
    O.derivative 0 f = dt T f := by
  rw [derivative,h]
  rfl

theorem derivative_open (h : O.cap = none) (f : Point d → E) (p : Point d) :
    O.derivative 0 f p = deriv (fun s => f (s,p.2)) p.1 := by
  rw [derivative,h]
  rfl

@[simp] theorem derivative_succ (j : Fin d) (f : Point d → E) :
    O.derivative j.succ f = dx f j := rfl

end CoordinateDomain

namespace CoordinateMetric

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
abbrev Vec (k : ℕ) := Fin k → ℝ

/-- Inertia counts eigenvalues with multiplicity. -/
structure Lorentz (G : Mat (d+1)) : Prop where
  symm : G.IsSymm
  unit : IsUnit G
  index : Symmetric.negativeIndex G = 1

theorem Lorentz.one_negative {G : Mat (d+1)} (h : Lorentz G) :
    {i | (Matrix.isHermitian_iff_isSymm.mpr h.symm).eigenvalues i < 0}.ncard = 1 :=
  (Symmetric.eigenvalue_counts h.symm).2.symm.trans h.index

def spatial (G : Mat (d+1)) : Mat d := G.submatrix Fin.succ Fin.succ

def row (G : Mat (d+1)) : Vec d := fun j => G 0 j.succ

def Spacelike (G : Mat (d+1)) : Prop := (spatial G).PosDef

def Timelike (G : Mat (d+1)) : Prop := G 0 0 < 0

def β (G : Mat (d+1)) : Vec d := (spatial G)⁻¹ *ᵥ row G

def shiftSq (G : Mat (d+1)) := β G ⬝ᵥ spatial G *ᵥ β G

def n (G : Mat (d+1)) := √(shiftSq G - G 0 0)

def ρ (G : Mat (d+1)) := √|G.det|

def a (G : Mat (d+1)) := -(ρ G) * G⁻¹ 0 0

def b (G : Mat (d+1)) : Vec d := fun i => ρ G * G⁻¹ 0 i.succ

def c (G : Mat (d+1)) : Mat d := ρ G • spatial G⁻¹

end CoordinateMetric

open CoordinateMetric

/-- A smooth Lorentzian metric in the specified coordinates.
Spacelike slices and timelikeness of the time vector are separate tests. -/
structure CoordinateMetric (d : ℕ) where
  domain : CoordinateDomain d
  g : Point d → Mat (d+1)
  smooth : domain.Smooth g
  lorentz : ∀ p ∈ domain.carrier, Lorentz (g p)

namespace CoordinateMetric

variable (M : CoordinateMetric d)

/-- Divergence form, applied to all components of the target at once. -/
def box (u : Point d → Eucl m) (p : Point d) : Eucl m :=
  (ρ (M.g p))⁻¹ • ∑ i, M.domain.derivative i
    (fun q => ∑ j, (ρ (M.g q) * (M.g q)⁻¹ i j) • M.domain.derivative j u q) p

/-- The coefficient matrices act as Euclidean endomorphisms. -/
structure Equation (H : Fin (d+1) → Point d → Operator m) (K : Point d → Operator m)
    (F u : Point d → Eucl m) : Prop where
  positive : 0 < m
  smooth_H : ∀ i, M.domain.Smooth (H i)
  smooth_K : M.domain.Smooth K
  continuous_F : ContinuousOn F M.domain.carrier
  regular_u : M.domain.HasOrder 2 u
  solves : ∀ p ∈ M.domain.carrier,
    -M.box u p = (∑ i, H i p (M.domain.derivative i u p)) + K p (u p) + F p

end CoordinateMetric
end Curvature.Wave
