import Curvature.Optical.Bootstrap.Prefix.Inverse
import Curvature.Optical.Bootstrap.Prefix.Cap
import Curvature.Geometry.NormalFoliation.Hessian

/-!
# The cap of a positive-duration prefix

The comparison index on this leaf is the original K₀. It differs
from the one used for the lapse comparison on the broad face.
The mass derivative is taken along the incoming ambient vector.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Sharp.Frame (SlabField basis)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat.Parameter (Time)
open Heat.Plane (Comparable)

def scalarField (f : PlaneEvent → ℝ) : SlabField 0 0 := fun p => (Tensor.scalarEquiv X).symm (f p)

namespace Branch

variable {K₀ s : ℝ} {σ : Sign} {w₀ : Sphere} (B : Branch K₀ s σ w₀) (z : ℝ)

def geometry := Hodge.Geometry.ofBroad (B.chart z) w₀

def P (t : Time s) : Comparable K₀ where
  one_le := B.one
  g y := (B.geometry z).γ (t,y)
  smooth := contDiffOn_univ.mp ((B.geometry z).γ_smooth.comp (f := fun x => (t.val,x))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨t.property,hx⟩)
  symm _ := (B.transport z).γ_symm ((B.geometry z).on_face (ClosedData.mem t.property))
  bounds x := B.comparison z (t,x) (ClosedData.mem t.property)

def P₀ := B.P z ⟨0,left_mem_Icc.mpr B.time.1.le⟩

def mass (q : PlaneEvent) :=
  let p := (B.geometry z).Φ q
  let e := OpenPartialHomeomorph.refl Space
  fderivWithin ℝ (B.d.tauIn e) (ClosedData.cylinder 0 s Space) p (B.d.B p) -
    B.d.nu p * (B.geometry z).τ q

def cap : CapFields where
  χ y := (B.geometry z).χ (0,y)
  kP y := (B.geometry z).kP (0,y)
  kappa y := (B.geometry z).kappa (0,y)
  kappaBar y := (B.geometry z).kappaBar (0,y)
  zeta y := (B.geometry z).zeta (0,y)
  defect y := (B.geometry z).defect (0,y)
  db y := Hodge.Geometry.dP (Real.log ∘ (B.geometry z).b) (0,y)
  n y := (B.geometry z).n (0,y)
  w y := (B.geometry z).w (0,y)
  mass y := B.mass z (0,y)

def Oriented : Prop :=
  ∀ y : X, let q : PlaneEvent := (0,y)
    let p := (B.geometry z).Φ q
    let e := Root.frame (B.P₀ z) y
    Bel.volume (B.d.flat p ((B.chart z).mem ((B.chart z).initial y))) (B.o.fibre p)
      ![B.d.T p,B.d.V p,(0,(B.geometry z).Z q (e 0)),(0,(B.geometry z).Z q (e 1))] = 1

def spatialLength (p : Event) :=
  let v := gradient 𝓘(ℝ,Space) (B.d.ambient.h p.1) (fun y => B.d.ambient.n (p.1,y)) p.2
  √(B.d.ambient.h p.1 p.2 v v)

def hessianLength (t : Time s) (x : Space) :=
  letI := tangent_finite 𝓘(ℝ,Space) x
  let M := NormalFoliation.sliceHessian (B.d.ambient.h t) (fun y => B.d.ambient.n (t,y)) x
  Tensor.metricNorm ((B.d.riemannian _ t.property).flat x) (Tensor.ofBilinear M.toBilinForm)

def normalTime (p : Event) :=
  (B.d.ambient.n p)⁻¹ * derivWithin (fun t => B.d.ambient.n (t,p.2)) (Icc 0 s) p.1

def ambientSize := ⨆ p ∈ ClosedData.cylinder 0 s Space, ENNReal.ofReal (B.spatialLength p)

def lapseSize :=
  B.ambientSize + ⨆ t : Time s,
    (eLpNorm (fun y => B.spatialLength ((B.geometry z).Φ (t,y))) 2 ((B.geometry z).area t) +
    eLpNorm (fun y => B.hessianLength t (B.face z (t,y))) 2 ((B.geometry z).area t) +
    eLpNorm (fun y => B.normalTime ((B.geometry z).Φ (t,y))) 4 ((B.geometry z).area t))

end Branch
end Curvature.Optical.Bootstrap
