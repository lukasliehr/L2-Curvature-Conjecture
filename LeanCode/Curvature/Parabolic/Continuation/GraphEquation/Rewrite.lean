import Curvature.Parabolic.Continuation.Setting
import Curvature.Parabolic.GraphCoefficients

/-!
# Subtracting the unit-speed plane

Lemma 21.7(a) (`st:paracont-b:graph-equation`). The change of dependent variable is performed on
the given interval. The time derivative can therefore be one-sided.
On each spatial slice the subtracted term is a constant.
-/

open Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Field Label strip slope point gamma spatial hessian rhs)
open Sobolev (axis)
open RicciCoordinates (grad)

def A (g : Field) (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) :=
  (gamma (g (point y (s+ρ))) p)⁻¹

def A₀ (g : Field) (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) :=
  A g s y ρ p - 1

def lower (g k : Field) (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) :=
  let x := point y (s+ρ)
  Graph.B (g x) (grad g x) (k x) p - 1

def remainder (f : Label → ℝ) (w : Label) := f w - w.1

def remainderRhs (g k : Field) (r : Label → ℝ) (w : Label) : ℝ :=
  (∑ i, ∑ j, A g w.1 w.2 (r w) (slope r w) i j * hessian r w i j) +
    lower g k w.1 w.2 (r w) (slope r w)

variable {J : Set ℝ} {f dt : Label → ℝ} {R lo hi : ℝ} {g k : Field}

theorem spatial_remainder (i : Fin 2) (f : Label → ℝ) :
    spatial i (remainder f) = spatial i f := by
  funext w
  exact deriv_sub_const (f := fun t : ℝ => f (w.1,w.2 + t • axis i)) (x := 0) w.1

theorem slope_remainder (f : Label → ℝ) : slope (remainder f) = slope f :=
  funext fun _ => PiLp.ext fun i => congrFun (spatial_remainder i f) _

theorem hessian_remainder (f : Label → ℝ) : hessian (remainder f) = hessian f := by
  funext w
  apply Matrix.ext
  intro i j
  rw [hessian,hessian,Matrix.of_apply,Matrix.of_apply,spatial_remainder]

theorem Regular.remainder_derivative (hf : Regular J f dt) {t : ℝ} (ht : t ∈ J) (y : Plane) :
    HasDerivWithinAt (fun z => remainder f (z,y)) (dt (t,y) - 1) J t :=
  (hf.time.derivative t ht y).sub (hasDerivAt_id' t).hasDerivWithinAt

theorem remainder_rhs (g k : Field) (f : Label → ℝ) (w : Label) :
    remainderRhs g k (remainder f) w = rhs g k f w - 1 := by
  have h : w.1 + remainder f w = f w := by unfold remainder; ring
  simp only [remainderRhs,A,lower,slope_remainder,hessian_remainder,h,
    rhs,Graph.trace,Graph.metric,Graph.source,Graph.Φ,add_sub_assoc]

theorem graph_equation_iff (hf : Regular J f dt) :
    Equation g k J f dt ↔ ∀ t ∈ J, ∀ y, HasDerivWithinAt (fun z => remainder f (z,y))
      (remainderRhs g k (remainder f) (t,y)) J t := by
  constructor
  · intro he t ht y
    rw [remainder_rhs,← he (show (t,y) ∈ strip J from ⟨ht,mem_univ _⟩)]
    exact hf.remainder_derivative ht y
  · intro he
    rintro ⟨t,y⟩ hw
    have hu := uniqueDiffOn_convex hf.time.interval.convex hf.interior t hw.1
    have hd := ((hf.remainder_derivative hw.1 y).derivWithin hu).symm.trans
      ((he t hw.1 y).derivWithin hu)
    rw [remainder_rhs] at hd
    change dt (t,y) = rhs g k f (t,y)
    exact sub_left_inj.mp hd

theorem positive_A (h : Data R lo hi g k) (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) :
    (A g s y ρ p).PosDef :=
  (Graph.gamma_positive (h.positive _) _).inv

theorem path_remainder (p : Path J) : remainder p.height = p.remainder :=
  funext fun _ => add_sub_cancel_left _ _

theorem Solution.remainder_derivative {a : ℝ} {S : WithTop ℝ}
    (u : Solution g k a S) {t : ℝ} (ht : t ∈ domain a S) (y : Plane) :
    HasDerivWithinAt (fun z => u.r (z,y)) (remainderRhs g k u.r (t,y)) (domain a S) t := by
  have he := (graph_equation_iff u.regular).mp u.equation t ht y
  rw [path_remainder] at he
  exact he

end Curvature.Parabolic.Continuation
