import Curvature.Initial.GraphExtension
import Curvature.Alignment.MatrixRoots.Smooth
import Curvature.Initial.GraphTail.Leaf

/-!
# Ambient realization of the five bootstrap terms

Lemma `st:fd067-2:bootstrap`. On the open chart use ordinary
Cartesian differentials before restricting to a compact prefix.
Write the projected form as a continuous bilinear map so that its
derivative has the two connection corrections in the prescribed slots.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Plane Label Ambient Φ)
open GraphExtension (U lapse normal projection covD second gauss)
open Continuity (frame length)
open RicciCoordinates (form field)
open Sobolev (axis classicalGradient)
set_option synthInstance.maxSize 1024

variable (c : ℝ) (g : Field) (f : Label → ℝ)

def gradient := Graph.metricGradient g (GraphExtension.lapse c g f)

def tangent (x v : Ambient) :=
  Continuity.derivative g (gradient c g f) x (projection c g f x v)

def project (x : Ambient) : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient -
    (form (g x) (GraphExtension.normal c g f x)).smulRight (GraphExtension.normal c g f x)

def normalDerivative (x : Ambient) : Ambient →L[ℝ] Ambient :=
  fderiv ℝ (GraphExtension.normal c g f) x +
    (Chart.christoffel (field g) x).flip (GraphExtension.normal c g f x)

def shape (x : Ambient) : Chart.Form Ambient :=
  (form (g x)).bilinearComp ((normalDerivative c g f x).comp (project c g f x)) (project c g f x)

def derivativeShape (x u v w : Ambient) :=
  fderiv ℝ (shape c g f) x u v w -
    (shape c g f x (Chart.christoffel (field g) x u v) w +
     shape c g f x v (Chart.christoffel (field g) x u w))

def gradientSize (x : Ambient) := length (g x) (gradient c g f x)
def tangentSize (x : Ambient) :=
  √(∑ i, length (g x) (tangent c g f x (frame (g x) i))^2)
def derivativeSize (x : Ambient) := Continuity.norm₃ (g x) (derivativeShape c g f x)

variable {c g f} {k : Field} {b : ℝ}

theorem shape_eq (h : GraphExtension.Chart g k b c f) (x v w : Ambient) :
    shape c g f x v w = second c g f x v w := by
  rw [second,h.covariant]
  rfl

theorem grad_smooth (h : GraphExtension.Chart g k b c f) :
    ContDiffOn ℝ ∞ (gradient c g f) (U c f) := by
  have hh : ContDiffOn ℝ ∞ (classicalGradient (GraphExtension.lapse c g f)) (U c f) :=
    (contDiffOn_piLp 2).mpr fun _ =>
      (h.smooth_lapse.fderiv_of_isOpen h.open_U (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
        contDiffOn_const
  have hi := Graph.inverse_smooth h.prepared.metric h.prepared.positive
  apply (contDiffOn_piLp 2).mpr
  intro i
  change ContDiffOn ℝ ∞ (fun x => ∑ j, (g x)⁻¹ i j * classicalGradient (GraphExtension.lapse c g f) x j) _
  exact ContDiffOn.sum fun j _ => (RicciCoordinates.coord_regular hi.contDiffOn i j).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hh)

theorem shape_smooth (h : GraphExtension.Chart g k b c f) :
    ContDiffOn ℝ ∞ (shape c g f) (U c f) := by
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  exact (h.smooth_second v w).congr fun x _ => shape_eq h x v w

theorem frame_smooth (h : GraphExtension.Chart g k b c f) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => frame (g x) i) (U c f) := by
  let G := Graph.Coefficient.project 3 ∘ g
  have he (x : Ambient) : (G x).val = g x :=
    Graph.Coefficient.project_eq (h.prepared.toData.metric_symm x)
  have hc : ContDiff ℝ ∞ G := (Graph.Coefficient.project 3).contDiff.comp h.prepared.metric
  have hm : MapsTo G (U c f) (Alignment.MatrixRoots.cone 3) := by
    intro x _
    change (G x).val.PosDef
    rw [he]
    exact h.prepared.positive _
  have hr : ContDiffOn ℝ ∞ (fun x => Continuity.invRoot (g x)) (U c f) := by
    refine ((Alignment.MatrixRoots.invRoot_smooth 3).comp hc.contDiffOn hm).congr ?_
    intro x hx
    rw [Function.comp_apply,Alignment.MatrixRoots.invRoot_eq (hm hx),he]
    rfl
  apply (contDiffOn_piLp 2).mpr
  intro j
  change ContDiffOn ℝ ∞ (fun x => ∑ l, Continuity.invRoot (g x) j l * axis i l) _
  exact ContDiffOn.sum fun l _ =>
    ((RicciCoordinates.coord j l).contDiff.comp_contDiffOn hr).mul contDiffOn_const

theorem connection_smooth (h : GraphExtension.Chart g k b c f) :
    ContDiffOn ℝ ∞ (Chart.christoffel (field g)) (U c f) :=
  (Local.of_radius h.prepared.toData).patch.chart.smooth_christoffel.mono (subset_univ _)

theorem tangent_smooth (h : GraphExtension.Chart g k b c f) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => tangent c g f x (frame (g x) i)) (U c f) := by
  have hP : ContDiffOn ℝ ∞ (fun x => projection c g f x (frame (g x) i)) (U c f) :=
    (frame_smooth h i).sub (((h.smooth_form.clm_apply h.smooth_normal).clm_apply
      (frame_smooth h i)).smul h.smooth_normal)
  have hd := (grad_smooth h).fderiv_of_isOpen h.open_U (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  exact (hd.clm_apply hP).add (((connection_smooth h).clm_apply hP).clm_apply (grad_smooth h))

theorem derivative_smooth (h : GraphExtension.Chart g k b c f) (i j l : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => derivativeShape c g f x (frame (g x) i) (frame (g x) j)
      (frame (g x) l)) (U c f) := by
  have hf := frame_smooth h
  have hG := (connection_smooth h).clm_apply (hf i)
  have hs := shape_smooth h
  have hd := hs.fderiv_of_isOpen h.open_U (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  exact (((hd.clm_apply (hf i)).clm_apply (hf j)).clm_apply (hf l)).sub
    (((hs.clm_apply (hG.clm_apply (hf j))).clm_apply (hf l)).add
      ((hs.clm_apply (hf j)).clm_apply (hG.clm_apply (hf l))))

end Curvature.Initial.Propagation
