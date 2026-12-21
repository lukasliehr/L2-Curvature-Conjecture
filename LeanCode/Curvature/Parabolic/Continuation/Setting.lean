import Curvature.Parabolic.Continuation.Setting.Integer
import Curvature.Parabolic.Fourier.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Graph solutions for continuation

Definition 21.4 (`st:paracont-b:setting`). The Cartesian graph
fields are those of Definition 20.15. A single physical H⁰ class
is represented at each order. Compact subintervals carry all
successive derivatives, with one-sided derivatives at their ends.
A closed solution includes a genuine extension to a later time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Ambient Field Label strip slope)
open Sobolev (L2Class Hs MultiIndex axis)

/-- The lower and upper ellipticity constants refer to the ambient
metric and use the same Cartesian frame as the compact perturbation. -/
structure Data (R lo hi : ℝ) (g k : Field) : Prop extends Graph.Data R g k where
  lower_pos : 0 < lo
  ordered : lo ≤ hi
  bounds : ∀ x v : Ambient, lo * ‖v‖ ^ 2 ≤ RicciCoordinates.form (g x) v v ∧
    RicciCoordinates.form (g x) v v ≤ hi * ‖v‖ ^ 2

/-- All included slices have the actual spatial first and second
partials. The time derivative uses the same interval on both faces. -/
structure Regular (J : Set ℝ) (f dt : Label → ℝ) : Prop where
  interior : (interior J).Nonempty
  spatial : Graph.SpatialRegular J f
  time : Graph.TimeRegular J f dt

abbrev Equation := Graph.equation

/-- The order-indexed paths agree in the common H⁰ realization.
Only values on the given time set enter these conditions. -/
structure Path (J : Set ℝ) where
  order : (j : ℕ) → ℝ → H j
  common : ∀ (j : ℕ) t, t ∈ J →
    realLower (show ((0:ℕ):ℝ) ≤ j by simp) 2 ℝ (order j t) = order 0 t
  smooth : ∀ (j : ℕ) (a b : ℝ), a < b → Icc a b ⊆ J →
    ContDiffOn ℝ ∞ (order j) (Icc a b)

namespace Path

variable {J : Set ℝ} (p : Path J)

def remainder (w : Label) := Hs.realRepresentative (p.order 2 w.1) w.2

def height (w : Label) := w.1 + p.remainder w

theorem lower {i j : ℕ} (h : i ≤ j) {t : ℝ} (ht : t ∈ J) :
    realLower (show (i:ℝ) ≤ j by exact_mod_cast h) 2 ℝ (p.order j t) = p.order i t := by
  apply realLower_injective (by simp : ((0:ℕ):ℝ) ≤ i)
  rw [realLower_trans,p.common j t ht,p.common i t ht]

theorem remainder_eq {j : ℕ} (hj : 2 ≤ j) {t : ℝ} (ht : t ∈ J) :
    (fun y => p.remainder (t,y)) = Hs.realRepresentative (p.order j t) := by
  change Hs.realRepresentative (p.order 2 t) = _
  rw [← p.lower hj ht]
  exact realLower_value (by norm_num) _ _

theorem remainder_continuous (t : ℝ) : Continuous (fun y => p.remainder (t,y)) :=
  Hs.realRepresentative_continuous (by norm_num) (p.order 2 t)

theorem compact (j : ℕ) {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J) (l : ℕ) :
    ContDiffOn ℝ l (p.order j) (Icc a b) :=
  (p.smooth j a b hab hJ).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)

end Path

/-- The last time is either a real number or infinity. -/
def domain (a : ℝ) (S : WithTop ℝ) : Set ℝ := {t | a ≤ t ∧ (t : WithTop ℝ) < S}

theorem domain_coe (a b : ℝ) : domain a b = Ico a b := by
  ext t
  simp [domain]

theorem domain_top (a : ℝ) : domain a ⊤ = Ici a := by
  ext t
  simp [domain]

structure Solution (g k : Field) (a : ℝ) (S : WithTop ℝ) where
  span : (a : WithTop ℝ) < S
  path : Path (domain a S)
  dt : Label → ℝ
  regular : Regular (domain a S) path.height dt
  equation : Equation g k (domain a S) path.height dt

variable {a b : ℝ} {S : WithTop ℝ} {g k : Field}

namespace Solution

variable (u : Solution g k a S)

abbrev r := u.path.remainder
abbrev f := u.path.height

def initial (j : ℕ) := u.path.order j a

include u in
theorem start : a ∈ domain a S := ⟨le_rfl,u.span⟩

theorem equation_at {t : ℝ} (ht : t ∈ domain a S) (y : Plane) :
    u.dt (t,y) = Graph.rhs g k u.f (t,y) := u.equation ⟨ht,mem_univ _⟩

theorem time_derivative {t : ℝ} (ht : t ∈ domain a S) (y : Plane) :
    HasDerivWithinAt (fun z => u.f (z,y)) (Graph.rhs g k u.f (t,y)) (domain a S) t :=
  u.equation_at ht y ▸ u.regular.time.derivative t ht y

end Solution

structure ClosedSolution (g k : Field) (a b : ℝ) where
  ordered : a ≤ b
  δ : ℝ
  positive : 0 < δ
  extension : Solution g k a ↑(b + δ)

namespace ClosedSolution

variable (u : ClosedSolution g k a b)

abbrev r := u.extension.r
abbrev f := u.extension.f
abbrev dt := u.extension.dt

theorem inside : Icc a b ⊆ domain a ↑(b + u.δ) := by
  rw [domain_coe]
  exact fun _ ht => ⟨ht.1,ht.2.trans_lt (lt_add_of_pos_right _ u.positive)⟩

theorem smooth (j l : ℕ) (hab : a < b) :
    ContDiffOn ℝ l (u.extension.path.order j) (Icc a b) :=
  u.extension.path.compact j hab u.inside l

theorem equation : Equation g k (Icc a b) u.f u.dt :=
  fun _ hw => u.extension.equation ⟨u.inside hw.1,hw.2⟩

theorem derivative {t : ℝ} (ht : t ∈ Icc a b) (y : Plane) :
    HasDerivWithinAt (fun z => u.f (z,y)) (Graph.rhs g k u.f (t,y)) (Icc a b) t :=
  (u.extension.time_derivative (u.inside ht) y).mono u.inside

end ClosedSolution

def IsClosedSolution (g k : Field) (a b : ℝ) (f : Label → ℝ) : Prop :=
  ∃ u : ClosedSolution g k a b, EqOn f u.f (strip (Icc a b))

end Curvature.Parabolic.Continuation
