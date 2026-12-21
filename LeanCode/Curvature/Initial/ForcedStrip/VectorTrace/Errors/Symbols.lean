import Curvature.Initial.ForcedStrip.VectorTrace.Time.Symbols
import Curvature.Initial.ForcedStrip.VectorTrace.Errors.Basic

/-!
# The ambient connection on arbitrary Cartesian vectors

In Proposition 49.20 (`st:initial-angular:vector-trace-prop`) use the
Cartesian lengths in (L4) for the connection and its first derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field)
open Continuity (frame length times)
open Low (symbols symbolLength)
open Norms (magnitude)
open Sobolev (sum_coord_axis axis classicalGradient)

namespace Errors

private theorem apply_bound (A : Ambient →L[ℝ] Ambient) (x : Ambient) {c : ℝ}
    (h : ∀ i, ‖A (axis i)‖ ≤ c) : ‖A x‖ ≤ 3 * c * ‖x‖ := by
  conv_lhs => rw [← sum_coord_axis x,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_smul,norm_smul,Real.norm_eq_abs]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i =>
    fun _ => mul_le_mul (PiLp.norm_apply_le x i) (h i) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by simp; ring)

private theorem component_bound {x : Ambient} {c : ℝ}
    (hc : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 3 * c := by
  conv_lhs => rw [← sum_coord_axis x]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_smul,Sobolev.norm_axis,mul_one,Real.norm_eq_abs]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)

private theorem bilinear_bound (A : Ambient →L[ℝ] Ambient →L[ℝ] Ambient) (x y : Ambient)
    {c : ℝ} (h : ∀ i j k, |A (axis j) (axis k) i| ≤ c) :
    ‖A x y‖ ≤ 27 * c * ‖x‖ * ‖y‖ := by
  refine (apply_bound (A x) y (c := 3 * (3 * c) * ‖x‖) ?_).trans_eq (by ring)
  intro k
  exact apply_bound (A.flip (axis k)) x fun j => component_bound (fun i => h i j k)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (h : Fields F g w V T B c ε) (hs : s ∈ times 2)

include H

theorem gamma_le (x u z : Ambient) :
    ‖Chart.christoffel (field g) x u z‖ ≤ 27 * symbolLength g x * ‖u‖ * ‖z‖ := by
  apply bilinear_bound
  intro i j l
  rw [Time.gamma H]
  exact Time.gamma_le g x i j l

private theorem derivative_axis (x : Ambient) (i j l r : Fin 3) :
    |fderiv ℝ (Chart.christoffel (field g)) x (axis r) (axis j) (axis l) i| ≤
      ‖classicalGradient (symbols g) x‖ := by
  let A : (Ambient →L[ℝ] Ambient →L[ℝ] Ambient) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp ((ContinuousLinearMap.apply ℝ Ambient (axis l)).comp
      (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] Ambient) (axis j)))
  let B : Low.Symbols →L[ℝ] ℝ := EuclideanSpace.proj (i,j,l)
  have he : A ∘ Chart.christoffel (field g) = B ∘ symbols g :=
    funext fun y => Time.gamma H y i j l
  have hc := contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth_christoffel
  have ha := A.hasFDerivAt.comp x (hc.differentiable (by simp) x).hasFDerivAt
  have hb := B.hasFDerivAt.comp x ((Time.symbols_smooth H).differentiable (by simp) x).hasFDerivAt
  change HasFDerivAt (A ∘ Chart.christoffel (field g)) _ x at ha
  rw [he] at ha
  have hh := DFunLike.congr_fun (ha.unique hb) (axis r)
  refine (congrArg abs hh).trans_le ?_
  exact (PiLp.norm_apply_le (fderiv ℝ (symbols g) x (axis r)) (i,j,l)).trans
    (PiLp.norm_apply_le (classicalGradient (symbols g) x) r)

theorem gamma_derivative_le (x u z t : Ambient) :
    ‖fderiv ℝ (Chart.christoffel (field g)) x u z t‖ ≤
      81 * ‖classicalGradient (symbols g) x‖ * ‖u‖ * ‖z‖ * ‖t‖ := by
  let A : Ambient →L[ℝ] Ambient :=
    ((ContinuousLinearMap.apply ℝ Ambient t).comp
      (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] Ambient) z)).comp
        (fderiv ℝ (Chart.christoffel (field g)) x)
  refine (apply_bound A u (c := 27 * ‖classicalGradient (symbols g) x‖ * ‖z‖ * ‖t‖)
    ?_).trans_eq (by ring)
  intro r
  exact bilinear_bound (fderiv ℝ (Chart.christoffel (field g)) x (axis r)) z t
    (fun i j l => derivative_axis H x i j l r)

end Errors
end Curvature.Initial.ForcedStrip.VectorTrace
