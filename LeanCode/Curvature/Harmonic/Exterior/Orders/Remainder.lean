import Curvature.Harmonic.Exterior.Orders.Principal
import Curvature.Measure.Mollifier.Weak

/-!
# Ordered derivatives in the exterior principal operator

Permute the free spatial indices and the two contracted indices only
after recovering the derivative of the individual smooth entry. This
identifies the linear part with the operator used by the absorption
estimate, with its two derivative slots at the front.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Orders

open Calculus.ProductDerivative (Index Field Word Component Factor Term Expression Data
  HasExpansion coefficient step ordered total)
open RicciCoordinates (Mat part axis grad)


private theorem append_letter (u : X → ℝ) (i : Index) (I : Word) :
    ordered (I ++ [i]) u = ordered I (part i u) := by
  induction I with
  | nil => rfl
  | cons j I ih => simp only [List.cons_append,Calculus.ProductDerivative.ordered_cons,ih]

private theorem metric_letter {G J : Field} {O : Set X} {x : X} (h : Data O G J) (hx : x ∈ O)
    (i j k : Index) (I : Word) :
    ordered I ((Component.metric i j k).value G J) x =
      ordered (I++[i]) (fun y => G y j k) x := by
  have he : (Component.metric i j k).value G J =ᶠ[𝓝 x] part i (fun y => G y j k) := by
    filter_upwards [h.openSet.mem_nhds hx] with y hy
    exact (RicciCoordinates.part_coord ((h.metric.contDiffAt
      (h.openSet.mem_nhds hy)).differentiableAt (by simp)) i j k).symm
  rw [append_letter]
  exact (Sobolev.directional_congr he _).eq_of_nhds

def metricPrincipal (i j k : Index) (I : Word) : Expression :=
  fun G J x => ∑ a, ∑ b, (G x)⁻¹ a b * ordered (a::b::I) ((Component.metric i j k).value G J) x

theorem leading_eq {G J : Field} {O : Set X} {x : X} (h : Data O G J) (hx : x ∈ O)
    (i j k : Index) (I : Word) :
    leading j k (i::I) G J x = metricPrincipal i j k I G J x := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine congrArg ((G x)⁻¹ a b * ·) ?_
  rw [metric_letter h hx,metric_letter h hx]
  have hp : (((i::I)++[a])++[b]).Perm ((a::b::I)++[i]) := by
    rw [List.append_assoc]
    have h₁ := List.perm_append_comm (l₁ := i::I) (l₂ := [a,b])
    have h₂ : (i::I).Perm (I++[i]) := List.perm_append_comm (l₁ := [i]) (l₂ := I)
    exact h₁.trans ((h₂.cons b).cons a)
  have he := RicciCoordinates.coord_regular h.metric j k
  exact Sobolev.directional_perm h.openSet
    (he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) le_rfl (hp.map axis) hx

def metricError (i j k : Index) (I : Word) : Expression :=
  covariant ricciBase (i::I).length (slots j k (i::I)) - metricPrincipal i j k I

def secondError (j k : Index) (I : Word) : Expression :=
  covariant secondBase I.length (slots j k I) -
    (fun G J => ordered I ((Component.second j k).value G J))

theorem metric_error (i j k : Index) (I : Word) :
    HasExpansion (I.length+3) 2 (metricError i j k I) := by
  refine (ricci_remainder j k (i::I)).congr ?_
  intro O G J h x hx
  exact congrArg (_ - ·) (leading_eq h hx i j k I).symm

theorem second_error (j k : Index) (I : Word) :
    HasExpansion (I.length+1) 2 (secondError j k I) :=
  second_remainder j k I

end Curvature.Harmonic.ExteriorChart.Orders
