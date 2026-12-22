import Curvature.Initial.CapIncrements.Algebra
import Curvature.Initial.CapIncrements.Normal
import Curvature.Parabolic.GraphCoefficients.Inverse

/-!
# Metric factors in Cartesian direction polynomials

For `st:fg084-1:cap-increments`, the spatial point is fixed and
the uniform constants use just the ellipticity in (G1).
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapIncrements
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart frame)
open Coercivity (velocity size smallDisk)
open DiagonalCaps (Geometry Caps)
open StructuredSymbol (Pair)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open RicciCoordinates (form)
open Parabolic.Graph (form_bound op_inverse)

theorem metric_entry (G : Geometry) (x : Space) (i j : Fin 3) : ‖G.g x i j‖ ≤ 2 := by
  let a := (axis i : Space)
  let b := (axis j : Space)
  have he (v : Space) : 0 ≤ form (G.g x) v v :=
    (show (0:ℝ) ≤ 1/2 * ‖v‖^2 by positivity).trans (G.elliptic x v).1
  have ha : form (G.g x) a a ≤ 2 := (G.elliptic x a).2.trans_eq (by simp [a])
  have hb : form (G.g x) b b ≤ 2 := (G.elliptic x b).2.trans_eq (by simp [b])
  have hp := he (a+b)
  have hm := he (a-b)
  have hs : form (G.g x) b a = form (G.g x) a b := G.metric.symmetric (mem_univ _) b a
  simp only [map_add,add_apply,hs] at hp
  simp only [map_sub,sub_apply,hs] at hm
  rw [Real.norm_eq_abs,← RicciCoordinates.form_axis (G.g x) i j]
  change |form (G.g x) a b| ≤ 2
  rw [abs_le]
  constructor <;> linarith

theorem inverse_entry (G : Geometry) (x : Space) (i j : Fin 3) : ‖(G.g x)⁻¹ i j‖ ≤ 2 := by
  have hi := op_inverse (G.positive x) (show (0:ℝ) < 1/2 by norm_num) (fun v => (G.elliptic x v).1)
  have he := form_bound (G.g x)⁻¹ (axis i) (axis j)
  rw [Sobolev.norm_axis,Sobolev.norm_axis,mul_one,mul_one] at he
  rw [Real.norm_eq_abs,← RicciCoordinates.form_axis (G.g x)⁻¹ i j]
  exact he.trans (hi.trans_eq (by norm_num))

variable {R C D : ℝ}

theorem Bound.sum_three {u : Fin 3 → Plane → ℝ} (h : ∀ i, Bound R C (u i)) :
    Bound R (3*C) (fun z => ∑ i, u i z) := by
  simp only [Fin.sum_univ_three,show 3*C = C+C+C by ring]
  exact ((h 0).add (h 1)).add (h 2)

theorem Bound.neg {u : Plane → ℝ} (hu : Bound R C u) :
    Bound R C (fun z => -u z) :=
  hu.compose (-ContinuousLinearMap.id ℝ ℝ) (fun a => by simp)

theorem Bound.sub {u v : Plane → ℝ} (hu : Bound R C u) (hv : Bound R D v) :
    Bound R (C+D) (fun z => u z - v z) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem Bound.constant_space {a : Space} (ha : ‖a‖ ≤ C) :
    Bound R C (fun _ => a) := by
  have hc := (norm_nonneg _).trans ha
  have he (w : Plane) : velocity (fun _ => a) w = fun _ => 0 := by
    funext y
    rw [velocity,fderiv_const_apply,zero_apply]
  refine ⟨fun _ _ => contDiffAt_const,fun _ _ => ha,?_,?_⟩
  · intro y _ i
    rwa [he,norm_zero]
  intro y _ i j
  rwa [he,velocity,fderiv_const_apply,zero_apply,norm_zero]

def formCost (C : ℝ) := 3 * (3 * (4*2*(4*C*C)))

theorem Bound.metric {u v : Plane → Space} (hu : Bound R C u) (hv : Bound R C v)
    (G : Geometry) (x : Space) :
    Bound R (formCost C) (fun z => G.metric.dot x (u z) (v z)) := by
  change Bound R (formCost C) (fun z => form (G.g x) (u z) (v z))
  simp only [RicciCoordinates.form_apply]
  exact Bound.sum_three (fun i => Bound.sum_three (fun j =>
    (Bound.const (metric_entry G x i j)).mul ((hu.component i).mul (hv.component j))))

end Curvature.Initial.CapIncrements
