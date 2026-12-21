import Curvature.Initial.Annulus.Auxiliary.Defects.Inputs

/-!
# Scalar curvature and divergence through one derivative

Lemma `st:initial-defects:aux`, part (3). Every differentiated
Christoffel symbol uses a derivative of the metric perturbation.
The quadratic and momentum terms each retain a small factor as
well, even when the additional derivative hits an inverse entry.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Defects
open Extension.Classical (christoffel scalarCurvature normKsq)
open Extension.Radial (partial₁)
open Parabolic.Graph (Field Ambient)
open Sobolev (axis)

variable {L : ℝ} (hL : 1 ≤ L)

def symbol (a i j : Fin 3) (D : Sample L) := christoffel partial₁ D.g a i j

include hL

theorem symbols (a i j : Fin 3) : Small (symbol (L := L) a i j) 2 := by
  have hc := Bounds.const (L := L) (1/2) 2
  have ht (l : Fin 3) := (inv_bounds hL 2 le_rfl a l).left
    (((metric_diff hL i j l).add (metric_diff hL j i l)).sub (metric_diff hL l i j))
  exact hc.left (Bounds.sum ht)

theorem scalar : Small (fun D : Sample L => scalarCurvature partial₁ D.g) 1 := by
  have hd (j l i : Fin 3) :=
    ((symbols hL i j l).deriv i).sub ((symbols hL i i l).deriv j)
  have hc (j l i a : Fin 3) :=
    ((symbols hL i i a).lower.mul (symbols hL a j l).lower.limited).sub
      ((symbols hL i j a).lower.mul (symbols hL a i l).lower.limited)
  have hh (l j : Fin 3) := (inv_bounds hL 1 (by decide) l j).left
    ((Bounds.sum (hd j l)).add (Bounds.sum fun i => Bounds.sum (hc j l i)))
  exact Bounds.sum fun l => Bounds.sum (hh l)

theorem square : Small (fun D : Sample L => normKsq D.g D.k) 1 := by
  have hh (i a j b : Fin 3) := (((inv_bounds hL 1 (by decide) i a).mul
    (inv_bounds hL 1 (by decide) j b)).left
    (tensor hL i j).lower.lower).mul (tensor hL a b).lower.lower.limited
  exact Bounds.sum fun i => Bounds.sum fun a => Bounds.sum fun j => Bounds.sum (hh i a j)

theorem energy : Small (fun D : Sample L => E D.g D.k) 1 :=
  (scalar hL).sub (square hL)

theorem momentum (j : Fin 3) : Small (fun D : Sample L => fun x => J D.g D.k x j) 1 := by
  have hc (i l a : Fin 3) :=
    ((symbols hL a i l).lower.mul (tensor hL a j).lower.lower.limited).add
      ((symbols hL a i j).lower.mul (tensor hL l a).lower.lower.limited)
  have ht (i l : Fin 3) := (inv_bounds hL 1 (by decide) i l).left
    (((tensor hL l j).lower.deriv i).sub (Bounds.sum (hc i l)))
  exact Bounds.sum fun i => Bounds.sum (ht i)

end Curvature.Initial.Annulus.Auxiliary.Defects
