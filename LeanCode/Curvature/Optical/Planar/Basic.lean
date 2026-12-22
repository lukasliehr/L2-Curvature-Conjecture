import Curvature.Sharp.Planar
import Curvature.Optical.ParallelFrame.Connection

/-!
# The planar metric, time connection and parallel frame

The first three parts of `st:planar:setting` do not require a bound
on density derivatives. The coordinate estimates and density bound
are specified separately. The metric is a total time family, and
its regularity and all bounds are required only on the stated slab.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X slab xt)
open Sharp.Frame (SlabField Basis₂ Slab Smooth frameLength densityBound)
open Sharp.Frame.SlabField (vector coordinate)
open Heat.Plane (Comparable)

abbrev Base := ℝ × X
abbrev strip (T : ℝ) : Set Base := Icc 0 T ×ˢ univ

structure Geometry (K T : ℝ) where
  time : T ∈ Ioc 0 1
  P : ℝ → Comparable K
  metric : ContDiffOn ℝ ∞ (fun z : Base => (P z.1).g z.2) (strip T)
  B : Base → X →L[ℝ] X
  connection : ContDiffOn ℝ ∞ B (strip T)
  compatible : ∀ t ∈ Icc 0 T, ∀ x v w : X,
    HasDerivWithinAt (fun r => (P r).g x v w)
      ((P t).g x (B (t,x) v) w + (P t).g x v (B (t,x) w)) (Icc 0 T) t
  e : ℝ → X → Basis₂
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : Base => e z.1 z.2 i) (strip T)
  ortho : ∀ t ∈ Icc 0 T, ∀ x i j, (P t).g x (e t x i) (e t x j) = if i = j then 1 else 0
  parallel : ∀ z ∈ strip T, ∀ i, SectionCurl.Dt (Icc 0 T) B
    (vector (fun y => e y.1 y.2 i)) z = 0
  bound : eLpNorm (fun x => ⨆ t ∈ Icc 0 T, ENNReal.ofReal (frameLength (P t) (e t) x)) 4 volume ≤
    ENNReal.ofReal K

namespace Geometry

variable {K T t : ℝ} (A : Geometry K T) {p q : ℕ}

def Density : Prop := ∀ t ∈ Icc 0 T, densityBound (A.P t)

def toSlab (hρ : A.Density) : Slab K T :=
  ⟨A.time,A.P,A.metric,A.e,A.smooth,A.ortho,A.bound,hρ⟩

abbrev Dt (F : SlabField p q) := SectionCurl.Dt (Icc 0 T) A.B F

def entries (F : SlabField p q) (z : Base) :=
  Sharp.Frame.components (A.e z.1 z.2) p q (F z)

def magnitude (F : SlabField p q) (z : Base) : ℝ := ‖A.entries F z‖

def coordSize : ℝ≥0∞ :=
  ∑ i, (eLpNorm (A.magnitude (coordinate i)) ⊤ (slab T) +
    xt T 2 ⊤ (A.magnitude fun z => Sharp.Frame.spatialGradient (A.P z.1)
      (fun y => coordinate i (z.1,y)) z.2) +
    xt T 2 ⊤ (A.magnitude (A.Dt (coordinate i))))

def initialSize : ℝ≥0∞ :=
  ∑ i, ∑ j, eLpNorm (fderiv ℝ (fun x => (A.P 0).g x (Sharp.Frame.basis i)
    (A.e 0 x j))) 2 volume

structure Coordinates : Prop where
  density : A.Density
  vectors : A.coordSize ≤ ENNReal.ofReal K
  initial : A.initialSize ≤ ENNReal.ofReal K

end Geometry
end Curvature.Optical.Planar
