import Curvature.Geometry.InverseMetric
import Curvature.Geometry.VectorFields

/-!
# Zero-shift coordinates and the normal second form

Coordinate conventions for `st:geometry:normal-foliation`. The time
direction is first. Spatial directions live in an arbitrary real
normed model E. All operations use the full ambient differential of
the smooth coordinate representatives on the chart domain.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalFoliation
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product-chart data, without any field equation or gauge
assumption on the spatial coordinates. -/
structure Block (U : Set (ℝ × E)) (n : ℝ × E → ℝ)
    (h : ℝ × E → Form E) (g : ℝ × E → Form (ℝ × E)) : Prop where
  ambient : IsMetricOn g U
  lapse : ContDiffOn ℝ ∞ n U
  positive : ∀ z ∈ U, 0 < n z
  spatial : ContDiffOn ℝ ∞ h U
  spacelike : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < h z v v
  block : ∀ z ∈ U, ∀ u v : ℝ × E, g z u v = -(n z)^2 * u.1 * v.1 + h z u.2 v.2

def time (E : Type*) [Zero E] : ℝ × E := (1,0)

def space (v : E) : ℝ × E := (0,v)

def spaceL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Lin E (ℝ × E) :=
  ContinuousLinearMap.inr ℝ ℝ E

@[simp] theorem spaceL_apply (v : E) : spaceL E v = space v := rfl

def slice {F : Type*} (f : ℝ × E → F) (t : ℝ) (x : E) : F := f (t,x)

def sliceDomain (U : Set (ℝ × E)) (t : ℝ) := (fun x => (t,x)) ⁻¹' U

def normal (n : ℝ × E → ℝ) (z : ℝ × E) : ℝ × E := (n z)⁻¹ • time E

def normalD (n : ℝ × E → ℝ) (g : ℝ × E → Form (ℝ × E)) (z : ℝ × E) : Lin E (ℝ × E) :=
  (fderiv ℝ (normal n) z + (christoffel g z).flip (normal n z)).comp (spaceL E)

theorem normalD_apply (n : ℝ × E → ℝ) (g : ℝ × E → Form (ℝ × E)) (z : ℝ × E) (u : E) :
    normalD n g z u = fderiv ℝ (normal n) z (space u) +
      christoffel g z (space u) (normal n z) := rfl

/-- The sign agrees with the signed form for squared normal length −1. -/
def k (n : ℝ × E → ℝ) (g : ℝ × E → Form (ℝ × E)) (z : ℝ × E) : Form E :=
  -((spaceL E).precomp ℝ).comp ((g z).comp (normalD n g z))

theorem k_apply (n : ℝ × E → ℝ) (g : ℝ × E → Form (ℝ × E)) (z : ℝ × E) (u v : E) :
    k n g z u v = -g z (normalD n g z u) (space v) := rfl

def shape (h K : ℝ × E → Form E) (z : ℝ × E) : Lin E E :=
  (h z).inverse.comp (K z)

def raised (h K : ℝ × E → Form E) (z : ℝ × E) (α β : Lin E ℝ) : ℝ :=
  K z ((h z).inverse α) ((h z).inverse β)

def square (h K : ℝ × E → Form E) (z : ℝ × E) : Form E :=
  ((shape h K z).precomp ℝ).comp (K z)

theorem square_apply (h K : ℝ × E → Form E) (z : ℝ × E) (u v : E) :
    square h K z u v = K z u (shape h K z v) := rfl

def spatialD (f : ℝ × E → ℝ) (z : ℝ × E) : Lin E ℝ :=
  (fderiv ℝ f z).comp (spaceL E)

def grad (h : ℝ × E → Form E) (f : ℝ × E → ℝ) (z : ℝ × E) : E :=
  (h z).inverse (spatialD f z)

def sliceGamma (h : ℝ × E → Form E) (z : ℝ × E) : Lin E (Lin E E) :=
  christoffel (slice h z.1) z.2

def hessian (h : ℝ × E → Form E) (f : ℝ × E → ℝ) (z : ℝ × E) : Form E :=
  (fderiv ℝ (spatialD f) z).comp (spaceL E) -
    (ContinuousLinearMap.compL ℝ E E ℝ (spatialD f z)).comp (sliceGamma h z)

theorem hessian_apply (h : ℝ × E → Form E) (f : ℝ × E → ℝ) (z : ℝ × E) (u v : E) :
    hessian h f z u v = fderiv ℝ (spatialD f) z (space u) v -
      spatialD f z (sliceGamma h z u v) := rfl

variable [FiniteDimensional ℝ E]

def mean (h K : ℝ × E → Form E) (z : ℝ × E) : ℝ := traceL (shape h K z)

def normSq (h K : ℝ × E → Form E) (z : ℝ × E) : ℝ :=
  traceL ((shape h K z).comp (shape h K z))

def laplacian (h : ℝ × E → Form E) (f : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  traceL ((h z).inverse.comp (hessian h f z))

end Curvature.NormalFoliation
