import Curvature.Parabolic.Continuation.Norms
import Curvature.Parabolic.GraphCoefficients

/-!
# Incoming graph families

Definition 21.17. The ambient data are smooth jointly in the
parameter and all three Cartesian variables. Each solution has
its own strictly later extension. No parameter regularity of
these extensions is part of the assumptions.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Ambient Field Label strip slope)
open Sobolev (L2Class Hs MultiIndex axis)

open Sobolev (Domain)

/-- Separate the choice of tolerance from the definition of
a family. All ambient bounds and both times are common. -/
structure ParametersAt (δ : ℝ) (d : ℕ) where
  dimension : 1 ≤ d
  Λ : Set (Domain d)
  isOpen : IsOpen Λ
  a : ℝ
  b : ℝ
  span : a < b
  R : ℝ
  lo : ℝ
  hi : ℝ
  g : Domain d → Field
  k : Domain d → Field
  data : ∀ l ∈ Λ, Data R lo hi (g l) (k l)
  small : ∀ l ∈ Λ, Graph.deviation (g l) ≤ Graph.epsilon δ
  smooth : ContDiffOn ℝ ∞ (fun z : Domain d × Ambient => (g z.1 z.2,k z.1 z.2)) (Λ ×ˢ univ)
  solution : ∀ l ∈ Λ, ClosedSolution (g l) (k l) a b
  initial : ∀ l (hl : l ∈ Λ) y, (solution l hl).r (a,y) = 0
  slope_le : ∀ l (hl : l ∈ Λ) w, w ∈ strip (Icc a b) →
    ‖slope (solution l hl).f w‖ ≤ Graph.epsilon δ

namespace ParametersAt

variable {δ : ℝ} {d : ℕ} (p : ParametersAt δ d)

abbrev interval := Icc p.a p.b

def r (l : p.Λ) := (p.solution l l.property).r
def f (l : p.Λ) := (p.solution l l.property).f
def order (j : ℕ) (l : p.Λ) := (p.solution l l.property).extension.path.order j

theorem height (l : p.Λ) (w : Label) : p.f l w = w.1 + p.r l w := rfl

theorem initial_zero (l : p.Λ) (y : Plane) : p.r l (p.a,y) = 0 := p.initial l l.property y

theorem initial_height (l : p.Λ) (y : Plane) : p.f l (p.a,y) = p.a := by
  rw [p.height,p.initial_zero,add_zero]

theorem slope_bound (l : p.Λ) (w : Label) (hw : w ∈ strip p.interval) :
    ‖slope (p.f l) w‖ ≤ Graph.epsilon δ := p.slope_le l l.property w hw

theorem time_smooth (j : ℕ) (l : p.Λ) : ContDiffOn ℝ ∞ (p.order j l) p.interval :=
  (p.solution l l.property).extension.path.smooth j _ _ p.span (p.solution l l.property).inside

theorem order_ae (j : ℕ) (l : p.Λ) {t : ℝ} (ht : t ∈ p.interval) :
    (fun y => p.r l (t,y)) =ᵐ[volume]
      (Hs.realPhysical (Nat.cast_nonneg j) (p.order j l t) : L2Class 2 ℝ) :=
  (p.solution l l.property).extension.path.remainder_ae j ((p.solution l l.property).inside ht)

theorem initial_class (j : ℕ) (l : p.Λ) : p.order j l p.a = 0 := by
  apply Hs.realPhysical_injective (Nat.cast_nonneg j)
  rw [map_zero]
  apply Lp.ext
  exact (p.order_ae j l (left_mem_Icc.mpr p.span.le)).symm.trans
    ((EventuallyEq.of_eq (funext (p.initial_zero l))).trans (Lp.coeFn_zero _ _ _).symm)

theorem equation (l : p.Λ) :
    Equation (p.g l) (p.k l) p.interval (p.f l) (p.solution l l.property).dt :=
  (p.solution l l.property).equation

theorem time_derivative (l : p.Λ) {t : ℝ} (ht : t ∈ p.interval) (y : Plane) :
    HasDerivWithinAt (fun z => p.f l (z,y)) (Graph.rhs (p.g l) (p.k l) (p.f l) (t,y)) p.interval t :=
  (p.solution l l.property).derivative ht y

end ParametersAt
end Curvature.Parabolic.Continuation
