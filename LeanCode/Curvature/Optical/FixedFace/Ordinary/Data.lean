import Curvature.Optical.FixedFace.CurvatureSize
import Curvature.Optical.FixedFace.Data
import Curvature.Optical.FixedFace.Ordinary.Components
import Curvature.Optical.FixedFace.Ordinary.Orientation

/-!
# Data and bounds for the ordinary face energy

Definition `st:fd109-2:ordinary-data`. The signed fields of the phase U are restricted to the face
`φ(t,y) = Φ_t(v,y)` and measured with the section metrics. The record adds the ray, energy,
curvature and cap bounds to the fixed face data. Every field is smooth up to both caps.
-/

open Filter Function Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open MeasureTheory
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S)

/-- The screen covector ζ on the face. -/
def torsion : SlabField 0 1 := C.faceField v fun p => one (C.zeta p)

/-- The trace free shear `χ̂` on the face. -/
def shearFree : SlabField 0 2 := C.faceField v fun p => two (C.shearHat p)

/-- The derivative `∇_B^P χ̂` on the face. -/
def incomingField : SlabField 0 2 := C.faceField v C.incomingShear

/-- The null second form of the fixed face data is the signed form `χ` of the slab. -/
theorem shear_eq : C.shear v = C.faceField v fun p => two (C.nullForm p) :=
  funext fun z => form_ext fun w => by
    rw [C.form_faceField,shear,form_bilinear]
    rfl

section Smoothness

variable {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S))

include hs in
theorem torsion_smooth : Smooth s (C.torsion v) :=
  C.faceField_smooth v hs (one_smooth C.zeta_smooth)

include hs in
theorem shearFree_smooth : Smooth s (C.shearFree v) :=
  C.faceField_smooth v hs (two_smooth C.shearHat_smooth)

include hs in
theorem incomingField_smooth : Smooth s (C.incomingField v) :=
  C.faceField_smooth v hs C.incomingShear_smooth

include hs hf in
theorem onFace_smooth : Smooth s (C.onFace v f) :=
  C.faceField_smooth v hs (zeroth.contDiff.comp_contDiffOn hf)

include hs hf in
theorem sectionGradient_smooth : Smooth s (C.sectionGradient v f) :=
  C.faceField_smooth v hs (one_smooth (B.dx_smooth hf))

end Smoothness

end Charts

/-- **Definition** `st:fd109-2:ordinary-data`. Fixed face data at level v over `[0,s]` with the
four ordinary bounds. The bulk norms are those of `n dt dA_t` and the cap norms those of `dA_0`.
The curvature sizes are taken in the oriented screen frames. -/
structure OrdinaryFace {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v s h : ℝ) :
    Prop extends Face C v s h where
  rays : (C.plane v time).Q (C.shear v) + (C.plane v time).Q (C.energyField v 2) +
      (C.plane v time).Q (C.energyField v 1) + (C.plane v time).Q (C.torsion v) ≤
        ENNReal.ofReal h
  energies : (C.plane v time).E (C.shear v) + (C.plane v time).E (C.torsion v) +
      (C.plane v time).bulk (C.onFace v C.tau) ⊤ +
        (C.plane v time).bulk (C.onFace v fun p => b B C.U p - 1) ⊤ ≤
          ENNReal.ofReal (h + K*η)
  curvature : ∑ i, eLpNorm (fun z => C.curvatureSizes v time z i) 2 (C.plane v time).ν ≤
      ENNReal.ofReal η
  caps : (C.plane v time).cap (C.shear v) 2 + (C.plane v time).cap (C.shear v) 4 +
      (C.plane v time).cap (C.torsion v) 2 + (C.plane v time).cap (C.torsion v) 4 +
        (C.plane v time).cap (C.sectionGradient v C.tau) 2 +
          (C.plane v time).cap (C.onFace v C.mass) 2 +
            (C.plane v time).cap (C.onFace v C.incomingLapse) 2 ≤ ENNReal.ofReal (K*η)

end Curvature.Optical.FixedFace
