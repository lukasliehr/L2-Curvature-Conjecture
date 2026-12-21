import Curvature.Initial.ForcedStrip.Phase.Basic
import Curvature.Initial.Continuity.Frame
import Curvature.Geometry.Bochner.Derivative

/-!
# Geometry of each leaf in the fixed ambient coordinates

Definition 49.5(S3), `st:initial-angular:setting`. The pullback
metric, area and intrinsic connection all use the same graph chart.
Ambient derivatives on the closed strip use its within differential.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field Mat)
open Continuity (frame)

namespace Phase
variable (F : Phase) (g : Field) (w : Sphere)

abbrev gamma (s : ℝ) : Plane → Mat 2 :=
  EntireGraph.induced (F.Q w) g (fun y => F.f w (s,y))

abbrev rho (s : ℝ) : Plane → ℝ :=
  EntireGraph.rho (F.Q w) g (fun y => F.f w (s,y))

abbrev chartArea (s : ℝ) : Measure Plane :=
  EntireGraph.chartArea (F.Q w) g (fun y => F.f w (s,y))

abbrev area (s : ℝ) : Measure Ambient :=
  EntireGraph.area (F.Q w) g (fun y => F.f w (s,y))

def leafConnection (s : ℝ) := Chart.christoffel (field (F.gamma g w s))

def D (s : ℝ) (U V : Plane → Plane) := Chart.vectorDeriv (F.leafConnection g w s) U V

def projection (x v : Ambient) : Ambient :=
  v - form (g x) v (F.N g w x) • F.N g w x

def gradScalar (φ : Ambient → ℝ) (x : Ambient) :=
  (form (g x)).inverse (fderivWithin ℝ φ (F.S w) x)

def nScalar (φ : Ambient → ℝ) (x : Ambient) :=
  form (g x) (F.N g w x) (F.gradScalar g w φ x)

def dP (φ : Ambient → ℝ) (x : Ambient) :=
  F.projection g w x (F.gradScalar g w φ x)

def vectorD (V : Ambient → Ambient) (x u : Ambient) :=
  fderivWithin ℝ V (F.S w) x u + Chart.christoffel (field g) x u (V x)

def vectorDP (V : Ambient → Ambient) (x u : Ambient) :=
  F.vectorD g w V x (F.projection g w x u)

def vectorN (V : Ambient → Ambient) (x : Ambient) :=
  F.vectorD g w V x (F.N g w x)

def q := F.nScalar g w (F.a g w)

def alpha := F.vectorN g w (F.N g w)

def theta (x u v : Ambient) :=
  form (g x) (F.vectorDP g w (F.N g w) x u) (F.projection g w x v)

def shape (x u : Ambient) := F.projection g w x (F.vectorDP g w (F.N g w) x u)

def H (x : Ambient) :=
  ∑ i, F.theta g w x (frame (g x) i) (frame (g x) i)

def thetaSq (x u v : Ambient) := form (g x) (F.shape g w x u) (F.shape g w x v)

def normThetaSq (x : Ambient) :=
  ∑ i, F.thetaSq g w x (frame (g x) i) (frame (g x) i)

def pairTwo (T U : Ambient → Ambient → Ambient → ℝ) (x : Ambient) :=
  ∑ i, ∑ j, T x (frame (g x) i) (frame (g x) j) * U x (frame (g x) i) (frame (g x) j)

def source (k : Field) (x : Ambient) :=
  F.normThetaSq g w x +
    F.nScalar g w (fun z => form (k z) (F.N g w z) (F.N g w z)) x +
    Chart.ricci (field g) x (F.N g w x) (F.N g w x)

def pullScalar (φ : Ambient → ℝ) (s : ℝ) (y : Plane) := φ (F.X w (s,y))

def leafHessian (φ : Ambient → ℝ) (s : ℝ) :=
  Chart.scalarHessian (field (F.gamma g w s)) (F.pullScalar w φ s)

def hessianP (φ : Ambient → ℝ) (x u v : Ambient) :=
  F.leafHessian g w φ (F.u (x,w)) (F.foot w x)
    (F.foot w (F.projection g w x u)) (F.foot w (F.projection g w x v))

def laplaceP (φ : Ambient → ℝ) (x : Ambient) :=
  Chart.scalarLaplace (field (F.gamma g w (F.u (x,w)))) (F.pullScalar w φ (F.u (x,w))) (F.foot w x)

def L (φ : Ambient → ℝ) (x : Ambient) :=
  F.nScalar g w φ x - (F.a g w x)⁻¹ * F.laplaceP g w φ x

open scoped MatrixOrder in
def orthogonalizer (G : Mat 2) := CFC.sqrt G⁻¹

def push (s : ℝ) (y : Plane) := fderiv ℝ (fun z => F.X w (s,z)) y

def leafFrame (x : Ambient) (i : Fin 2) :=
  F.push w (F.u (x,w)) (F.foot w x)
    (euclideanOperator (orthogonalizer (F.gamma g w (F.u (x,w)) (F.foot w x))) (Sobolev.axis i))

def divP (V : Ambient → Ambient) (x : Ambient) :=
  ∑ i, form (g x) (F.vectorD g w V x (F.leafFrame g w x i)) (F.leafFrame g w x i)

def divOneForm (β : Ambient → Ambient →L[ℝ] ℝ) :=
  F.divP g w (fun x => F.projection g w x ((form (g x)).inverse (β x)))

end Phase

/-- The equation in (S2) uses the geometric quantities of (S3). -/
def S3 (g k : Field) (F : Phase) : Prop :=
  ∀ w x, x ∈ F.S w → F.H g w x - form (k x) (F.N g w x) (F.N g w x) = 1 - F.a g w x

end Curvature.Initial.ForcedStrip
