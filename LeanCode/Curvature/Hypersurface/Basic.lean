import Curvature.Geometry.RicciFrames
import Curvature.LinearAlgebra.Diagonal

/-!
# An adapted chart of a metric hypersurface

Definitions and sign conventions for 10.34–10.37. The embedding has
coordinate map `L` in the two adapted charts. Both metric fields and the
normal vary on their actual open sets. In particular `normalD` includes the
ordinary derivative of the normal in the ambient coordinates.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Hypersurface

open Chart

/-- Slice data in adapted coordinates. The normal can have either sign. -/
structure Slice (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  U : Set E
  V : Set F
  L : Lin E F
  g : F → Form F
  h : E → Form E
  N : E → F
  ε : ℝ
  sign : ε * ε = 1
  codim : finrank ℝ F = finrank ℝ E + 1
  ambient : IsMetricOn g V
  metric : IsMetricOn h U
  maps : MapsTo L U V
  injective : Function.Injective L
  positive : ∀ x ∈ U, ∀ u, u ≠ 0 → 0 < h x u u
  smooth : ContDiffOn ℝ ∞ N U
  unit : ∀ x ∈ U, g (L x) (N x) (N x) = ε
  normal : ∀ x ∈ U, ∀ u, g (L x) (N x) (L u) = 0
  induced : ∀ x ∈ U, ∀ u v, h x u v = g (L x) (L u) (L v)

namespace Slice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Slice E F)

/-- Covariant derivative of an ambient vector field along the inclusion. -/
def along (Y : E → F) (x u : E) : F :=
  fderiv ℝ Y x u + christoffel s.g (s.L x) (s.L u) (Y x)

/-- Ambient covariant derivative of the unit normal as a linear map. -/
def normalD (x : E) : Lin E F :=
  fderiv ℝ s.N x + ((christoffel s.g (s.L x)).flip (s.N x)).comp s.L

theorem normalD_apply (x u : E) : s.normalD x u = s.along s.N x u := rfl

/-- The signed second fundamental form. -/
def b (x : E) : Form E :=
  s.ε • (s.L.precomp ℝ).comp ((s.g (s.L x)).comp (s.normalD x))

theorem b_apply (x u v : E) :
    s.b x u v = s.ε * s.g (s.L x) (s.normalD x u) (s.L v) := rfl

def shape (x : E) : Lin E E := (s.h x).inverse.comp (s.b x)

theorem shape_lower {x : E} (hx : x ∈ s.U) (u v : E) :
    s.h x (s.shape x u) v = s.b x u v := by
  rw [shape, ContinuousLinearMap.comp_apply, (s.metric.invertible x hx).self_apply_inverse]

def coefficient (x : E) (V : F) : ℝ := s.ε * s.g (s.L x) V (s.N x)

def project (x : E) (V : F) : F := V - s.coefficient x V • s.N x

def electric (x u v : E) : ℝ :=
  curvatureValue s.g (s.L x) (s.N x) (s.L u) (s.N x) (s.L v)

/-- Intrinsic derivative of the two lower slots of the second form. -/
def db (x u v w : E) : ℝ :=
  fderiv ℝ s.b x u v w - s.b x (christoffel s.h x u v) w -
    s.b x v (christoffel s.h x u w)

variable [FiniteDimensional ℝ E]

def mean (x : E) : ℝ := traceL (s.shape x)

def normSq (x : E) : ℝ := traceL ((s.shape x).comp (s.shape x))

end Slice
end Curvature.Hypersurface
