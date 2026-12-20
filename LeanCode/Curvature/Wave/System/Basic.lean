import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Symmetric first-order systems

Definition 18.5 (`st:wave:system-setting`). Fields have total representatives.
Every regularity and equation hypothesis refers to the specified domain.
At the two time caps we use the derivative within the full time interval.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Wave

abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Point (d : ℕ) := ℝ × Eucl d
abbrev Operator (q : ℕ) := Eucl q →L[ℝ] Eucl q

variable {d q : ℕ}

def slab (T : ℝ) : Set (Point d) := {p | p.1 ∈ Icc 0 T}

def RelOpen (T : ℝ) (D : Set (Point d)) : Prop :=
  ∃ O, IsOpen O ∧ D = slab T ∩ O

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dt (T : ℝ) (f : Point d → E) (p : Point d) : E :=
  derivWithin (fun s => f (s, p.2)) (Icc 0 T) p.1

def dx (f : Point d → E) (j : Fin d) (p : Point d) : E :=
  deriv (fun s : ℝ => f (p.1, p.2 + s • EuclideanSpace.single j 1)) 0

/-- Continuous partial derivatives, including the one-sided derivatives at
the caps. Spatial derivatives only use lines through the point on its slice. -/
structure Regular (T : ℝ) (D : Set (Point d)) (f : Point d → E) : Prop where
  cont : ContinuousOn f D
  time : ∀ p ∈ D, HasDerivWithinAt (fun s => f (s, p.2)) (dt T f p) (Icc 0 T) p.1
  space : ∀ j p, p ∈ D →
    HasDerivAt (fun s : ℝ => f (p.1, p.2 + s • EuclideanSpace.single j 1)) (dx f j p) 0
  dt_cont : ContinuousOn (dt T f) D
  dx_cont : ∀ j, ContinuousOn (dx f j) D

/-- Continuous partial derivatives up to any finite order. -/
def RegularOrder (T : ℝ) (D : Set (Point d)) : ℕ → (Point d → E) → Prop
  | 0, f => ContinuousOn f D
  | n + 1, f => Regular T D f ∧ RegularOrder T D n (dt T f) ∧
      ∀ j, RegularOrder T D n (dx f j)

theorem regularOrder_one_iff {T : ℝ} {D : Set (Point d)} {f : Point d → E} :
    RegularOrder T D 1 f ↔ Regular T D f :=
  ⟨fun h => h.1, fun h => ⟨h, h.dt_cont, h.dx_cont⟩⟩

end Derivatives

structure System (d q : ℕ) where
  A₀ : Point d → Operator q
  A : Fin d → Point d → Operator q
  B : Point d → Operator q

namespace System

variable (S : System d q)

/-- Regularity and symmetry of the system, independent of the particular
source and solution. The lower-order coefficient can be nonsymmetric. -/
structure RegularOn (T : ℝ) (D : Set (Point d)) : Prop where
  t_pos : 0 < T
  relative_open : RelOpen T D
  A₀_reg : Regular T D S.A₀
  A_reg : ∀ j, Regular T D (S.A j)
  B_cont : ContinuousOn S.B D
  A₀_sym : ∀ p ∈ D, IsSelfAdjoint (S.A₀ p)
  A_sym : ∀ j p, p ∈ D → IsSelfAdjoint (S.A j p)

def Solves (T : ℝ) (D : Set (Point d)) (U F : Point d → Eucl q) : Prop :=
  ∀ p ∈ D, S.A₀ p (dt T U p) + (∑ j, S.A j p (dx U j p)) + S.B p (U p) = F p

def energy (U : Point d → Eucl q) (p : Point d) : ℝ :=
  (1 / 2 : ℝ) * ⟪U p, S.A₀ p (U p)⟫

def flux (U : Point d → Eucl q) (j : Fin d) (p : Point d) : ℝ :=
  (1 / 2 : ℝ) * ⟪U p, S.A j p (U p)⟫

def correction (T : ℝ) (p : Point d) : Operator q :=
  (1 / 2 : ℝ) • dt T S.A₀ p + (1 / 2 : ℝ) • (∑ j, dx (S.A j) j p) - S.B p

def symCorrection (T : ℝ) (p : Point d) : Operator q :=
  (1 / 2 : ℝ) • (S.correction T p + star (S.correction T p))

/-- The order bounds at one point. Positivity of the lower constant
is a separate hypothesis wherever needed. -/
def CoerciveAt (lam Λ : ℝ) (p : Point d) : Prop :=
  ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, S.A₀ p ξ⟫ ∧ ⟪ξ, S.A₀ p ξ⟫ ≤ Λ * ‖ξ‖ ^ 2

/-- Speed is given by the upper and lower quadratic-form inequalities.
The nonnegative sign of `v` is part of the definition. -/
def SpeedAt (v : ℝ) (p : Point d) : Prop :=
  0 ≤ v ∧ ∀ ω : Eucl d, ‖ω‖ = 1 → ∀ ξ : Eucl q,
    |∑ j, ω j * ⟪ξ, S.A j p ξ⟫| ≤ v * ⟪ξ, S.A₀ p ξ⟫

end System

def cone (T R v : ℝ) (x₀ : Eucl d) : Set (Point d) :=
  {p | p.1 ∈ Icc 0 T ∧ ‖p.2 - x₀‖ < R - v * p.1}

def closedCone (T R v : ℝ) (x₀ : Eucl d) : Set (Point d) :=
  {p | p.1 ∈ Icc 0 T ∧ ‖p.2 - x₀‖ ≤ R - v * p.1}

def System.coneEnergy (S : System d q) (U : Point d → Eucl q) (R v : ℝ) (x₀ : Eucl d)
    (t : ℝ) : ℝ := ∫ x in ball x₀ (R - v * t), S.energy U (t, x)

def forceSize (F : Point d → Eucl q) (R v : ℝ) (x₀ : Eucl d) (t : ℝ) : ℝ :=
  Real.sqrt (∫ x in ball x₀ (R - v * t), ‖F (t, x)‖ ^ 2)

/-- The first conclusion of Proposition 18.8, allowing any nonnegative
uniform majorant `C` on the closed cone. -/
def ConeEstimate (d q : ℕ) : Prop :=
  ∀ {S : System d q} {T R v lam Λ C : ℝ} {x₀ : Eucl d} {D : Set (Point d)}
    {U F : Point d → Eucl q},
    S.RegularOn T D → 0 < R → 0 ≤ v → closedCone T R v x₀ ⊆ D →
    0 < lam → lam ≤ Λ → (∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p) →
    (∀ p ∈ closedCone T R v x₀, S.SpeedAt v p) →
    0 ≤ C → (∀ p ∈ closedCone T R v x₀, ‖S.correction T p‖ ≤ C) →
    ContinuousOn F D → Regular T D U → S.Solves T D U F →
    ∀ t ∈ Icc 0 T, 0 < R - v * t →
    Real.sqrt (S.coneEnergy U R v x₀ t) ≤ Real.exp (lam⁻¹ * C * t) *
      (Real.sqrt (S.coneEnergy U R v x₀ 0) +
        (1 / Real.sqrt (2 * lam)) * ∫ s in (0 : ℝ)..t, forceSize F R v x₀ s)

end Curvature.Wave
