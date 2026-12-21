import Curvature.Parabolic.Coefficients.Views

/-!
# Spatial coefficients on the graph path

Proposition `sc:parabolic:geometric-reduction`. Coefficients use the
path on the entire closed time interval. The identity for the resulting
square integrable field holds almost everywhere in the open interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square realZero)
open Composition (X Z)
open Sobolev (Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 95000
attribute [local instance 2000] HeatInverse.normedZero

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r T : ℝ} {hT : 0 < T}

namespace Data

theorem matrix_subst (h : Data a b y₀ r) (t : ℝ) (q : H4 Z) (x : X) :
    rep (matrixH (h.subst t q)) x = a (t,x,rep q x) := by
  apply PiLp.ext
  intro i
  rw [matrixH_apply,h.subst_apply]
  rfl

theorem scalar_subst (h : Data a b y₀ r) (t : ℝ) (q : H4 Z) (x : X) :
    rep (scalarH (h.subst t q)) x = b (t,x,rep q x) := by
  rw [scalarH_apply,h.subst_apply]
  rfl

theorem aPath_apply (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2)
    (t : Times T) (x : X) :
    rep (h.aPath v w t) x = a (t,x,rep (Q (trace5 v + path5 (hT := hT) w t)) x) :=
  (congrArg (fun u : H4 Mat => rep u x) ((h.aPath_eq v w t).trans
    (congrArg matrixH (h.pairPath_apply v w t)))).trans (h.matrix_subst t _ x)

theorem bPath_apply (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2)
    (t : Times T) (x : X) :
    rep (h.bPath v w t) x = b (t,x,rep (Q (trace5 v + path5 (hT := hT) w t)) x) :=
  (congrArg (fun u : H 4 => rep u x) ((h.bPath_eq v w t).trans
    (congrArg scalarH (h.pairPath_apply v w t)))).trans (h.scalar_subst t _ x)

end Data
end Curvature.Parabolic.Coefficients
