import Curvature.Optical.FixedFace.Family

/-!
# Provisional data on a fixed face

Definition `st:fm109-2:fixed-face-data`. The data are the slice maps of `Charts`, a level v, a
height `0 < s ≤ S` and a size `0 ≤ h ≤ 1/1000` with the displayed bounds for the section metric
at time zero and for the null second form χ. The bulk norms use `dν_H = n dt dA_t`, the cap norms
use `dA_0`, and coordinate derivatives use the Euclidean square sum. The cylinder for the phase
`-U` at the level `-v` with `N = V` and the plane energy of the face are built from the slice maps.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Cylinder (Base domain)
open Heat.Plane (X)
open Sharp.Frame (SlabField Smooth)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η}

namespace Charts

variable (C : Charts B K) (v : ℝ) {s : ℝ}

/-- The Euclidean length of the first coordinate derivatives of the section metric at time zero. -/
def initialGradient (y : X) : ℝ := √(∑ i, ∑ a, ∑ b,
  (fderiv ℝ (fun x => C.gamma v (0,x)) y (Sobolev.axis i) (Sobolev.axis a) (Sobolev.axis b)) ^ 2)

/-- The null second form χ of the face as a covariant tensor field. -/
def shear : SlabField 0 2 := bilinear (C.chi v)

theorem shear_smooth (hs : s ∈ Ioc 0 S) : Smooth s (C.shear v) :=
  bilinear_smooth (C.chi_smooth v hs)

end Charts

/-- Provisional data on the face at level v over `[0,s]`, of size h. -/
structure Face (C : Charts B K) (v s h : ℝ) : Prop where
  time : s ∈ Ioc 0 S
  small : h ∈ Icc (0:ℝ) (1/1000)
  metric : eLpNorm (C.initialGradient v) 2 volume ≤ ENNReal.ofReal K
  ray : (C.plane v time).Q (C.shear v) ≤ ENNReal.ofReal h
  initial : (C.plane v time).cap (C.shear v) 2 + (C.plane v time).cap (C.shear v) 4 ≤
    ENNReal.ofReal (K*η)
  energy : (C.plane v time).bulk (C.shear v) 2 +
      (C.plane v time).bulk ((C.plane v time).gradient (C.shear v)) 2 +
        (C.plane v time).bulk ((C.plane v time).DL (C.shear v)) 2 ≤ ENNReal.ofReal h

namespace Face

variable {C : Charts B K} {v s h : ℝ} (F : Face C v s h)

/-- The cylinder of the face. -/
abbrev cylinder := C.cylinder v F.time

/-- The plane energy of the face. -/
abbrev plane := C.plane v F.time

end Face
end Curvature.Optical.FixedFace
