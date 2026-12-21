import Curvature.ScalarRegion.ClosedCuts.Fields
import Curvature.ScalarRegion.ClosedCuts.Current
import Curvature.ScalarRegion.Setting.Projection

/-!
# Maximal frame on a scalar cut

Lemma 124.7 (`st:fm187-1:cut-energy`). The additional data used from
the reference slab are its adapted frame, the vanishing trace, and
the upper bounds on lapse and time width. All differentiations use
the original open spatial chart, up to both closed time faces.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

structure Frame (R : CutData) where
  e : ChartPoint → Basis Slot ℝ ChartPoint
  smooth : ∀ i, ChartSmooth R.O (fun p => e p i)
  ortho : ∀ p ∈ R.O, Observer.LorentzFrame (R.g p).toBilinForm (e p) 0
  first : ∀ p ∈ R.O, e p 0 = R.T p
  maximal : ∀ p ∈ R.O, ∑ i : Spatial,
    R.g p (Region.D R.O R.g R.T p (e p i.succ)) (e p i.succ) = 0
  lapse_le : ∀ p ∈ R.O, R.n p ≤ 1
  width_le : R.last - R.start ≤ 1

namespace Frame

variable {R : CutData} (F : Frame R)

def a (p : ChartPoint) (i : Spatial) :=
  fderivWithin ℝ (Real.log ∘ R.n) R.O p (F.e p i.succ)

def k (p : ChartPoint) (i j : Spatial) :=
  -R.g p (Region.D R.O R.g R.T p (F.e p i.succ)) (F.e p j.succ)

def entry (p L : ChartPoint) (i : Spatial) := R.g p (L - R.T p) (F.e p i.succ)

def gradient (_F : Frame R) (f : ChartPoint → ℝ) (p : ChartPoint) :=
  (R.g p).inverse (fderivWithin ℝ f R.O p)

/-- The scalar wave operator. Its equality with the signed Hessian trace
uses the actual frame at the point. -/
def source (f : ChartPoint → ℝ) := R.div (F.gradient f)

end Frame
end Curvature.ScalarRegion
