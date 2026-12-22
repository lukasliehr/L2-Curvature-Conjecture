import Curvature.Initial.TrialCurvature.Hodge.Decay

/-!
# Euclidean Hodge identity for the Hessian columns

The curl of each horizontal Hessian column vanishes. Its
divergence is the corresponding derivative of the planar trace.
This comparison uses Lebesgue measure in the original coordinates.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane spatial slope hessian strip)
open Continuity (times box)
open GraphExtension (plus)
open GraphExtension.Decay (Fast)
open Propagation (Controlled Vanishes)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Local (rotate)
open Planar (D)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f : Label → ℝ} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}


namespace Hodge

def column (f : Label → ℝ) (s : ℝ) (i j : Fin 2) (y : Plane) := hessian f (s,y) i j

variable (h : GraphExtension.Chart g k b c (plus f))
    (hf : ContDiff ℝ ∞ (fun y => f (s,y))) (hs : s ∈ times b)

include hf

theorem column_eq (i j : Fin 2) :
    column f s i j = D i (D j (fun y => f (s,y))) := by
  have he : (fun y => spatial j f (s,y)) = D j (fun y => f (s,y)) :=
    funext fun y => (hf.differentiable (by simp) y).lineDeriv_eq_fderiv
  funext y
  change lineDeriv ℝ (fun z => spatial j f (s,z)) y (axis i) = _
  rw [he]
  exact ((Planar.partial_smooth hf j).differentiable (by simp) y).lineDeriv_eq_fderiv

theorem third_eq (i j k : Fin 2) (y : Plane) :
    third f (s,y) i j k = D i (column f s j k) y := by
  change lineDeriv ℝ (column f s j k) y (axis i) = _
  rw [column_eq hf]
  exact ((Planar.partial_smooth (Planar.partial_smooth hf k) j).differentiable
    (by simp) y).lineDeriv_eq_fderiv

theorem curl (k : Fin 2) :
    D 0 (column f s 1 k) = D 1 (column f s 0 k) := by
  rw [column_eq hf,column_eq hf]
  exact Planar.interchange (Planar.partial_smooth hf k) _ _

theorem divergence (i k : Fin 2) (y : Plane) :
    D i (column f s i k) y = third f (s,y) k i i := by
  rw [third_eq hf,column_eq hf,column_eq hf,Planar.interchange hf i k,
    Planar.interchange (Planar.partial_smooth hf i) i k]

def energy (f : Label → ℝ) (s : ℝ) (k : Fin 2) :=
  Planar.gradientSq (column f s 0 k) (column f s 1 k)

def square (f : Label → ℝ) (s : ℝ) (k : Fin 2) (y : Plane) :=
  (∑ j, third f (s,y) k j j)^2

include h hs

omit hf in
theorem energy_integrable (k : Fin 2) : Integrable (energy f s k) volume := by
  have h₀ := hessian_field h hs 0 k
  have h₁ := hessian_field h hs 1 k
  exact ((((h₀.first 0).sq.integrable.add (h₀.first 1).sq.integrable).add
    (h₁.first 0).sq.integrable).add (h₁.first 1).sq.integrable)

theorem square_integrable (k : Fin 2) : Integrable (square f s k) volume := by
  have h₀ := hessian_field h hs 0 k
  have h₁ := hessian_field h hs 1 k
  have hm := (h₀.first 0).mem.add (h₁.first 1).mem
  have he : square f s k = fun y =>
      (D 0 (column f s 0 k) y + D 1 (column f s 1 k) y)^2 := by
    funext y
    rw [square,Fin.sum_univ_two,divergence hf,divergence hf]
  rw [he]
  exact (memLp_two_iff_integrable_sq hm.1).mp hm

theorem column_hodge (k : Fin 2) : (∫ y, energy f s k y) = ∫ y, square f s k y := by
  have h₀ : Planar.Field (column f s 0 k) := hessian_field h hs 0 k
  have h₁ : Planar.Field (column f s 1 k) := hessian_field h hs 1 k
  rw [energy,Planar.hodge h₀ h₁,curl hf]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,square,Fin.sum_univ_two,
    divergence hf]

theorem slice_hodge : (∫ y, thirdSize f (s,y)^2) = ∫ y, laplaceSize f (s,y)^2 := by
  have he (y : Plane) : thirdSize f (s,y)^2 = energy f s 0 y + energy f s 1 y := by
    rw [thirdSize,Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_two,third_eq hf,energy,Planar.gradientSq]
    ring
  have hl (y : Plane) : laplaceSize f (s,y)^2 = square f s 0 y + square f s 1 y := by
    rw [laplaceSize,Real.sq_sqrt (by positivity),Fin.sum_univ_two]
    rfl
  simp_rw [he,hl]
  rw [integral_add (energy_integrable h hs 0) (energy_integrable h hs 1),
    integral_add (square_integrable h hf hs 0) (square_integrable h hf hs 1),
    column_hodge h hf hs 0,column_hodge h hf hs 1]

end Hodge

end Curvature.Initial.TrialCurvature
