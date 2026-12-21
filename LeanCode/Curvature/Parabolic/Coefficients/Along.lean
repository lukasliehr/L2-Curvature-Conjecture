import Curvature.Parabolic.Coefficients.Projections
import Curvature.Parabolic.Coefficients.Substitution
import Curvature.Parabolic.Principal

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

private def along {Y G V : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → Y → G) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (L : V →L[ℝ] Y) (v : V) (p : C(Times T,V)) : C(Times T,G) :=
  ⟨fun t => f t (L (v + p t)),
    hf.continuous.comp (continuous_subtype_val.prodMk
      (L.continuous.comp ((continuous_const (y := v)).add p.continuous)))⟩

namespace Data

def subst (h : Data a b y₀ r) (t : ℝ) (q : H4 Z) : H4 Packed :=
  (h.vector h.exterior_point.choose_spec).value (t,q)

theorem subst_apply (h : Data a b y₀ r) (t : ℝ) (q : H4 Z) (x : X) :
    rep (h.subst t q) x = slice a b t (x,rep q x) :=
  h.value_apply h.exterior_point.choose_spec t q x

theorem subst_smooth (h : Data a b y₀ r) : ContDiff ℝ ∞ (Function.uncurry h.subst) := by
  have hc := (h.vector h.exterior_point.choose_spec).contDiff
  rw [univ_prod_univ] at hc
  exact contDiffOn_univ.mp hc

def pairPath (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) :
    C(Times T,H4 Packed) :=
  along h.subst h.subst_smooth Q (trace5 v) (path5 (hT := hT) w)

theorem pairPath_apply (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) (t : Times T) :
    h.pairPath v w t = h.subst t (Q (trace5 v + path5 (hT := hT) w t)) := rfl

end Data
end Curvature.Parabolic.Coefficients
