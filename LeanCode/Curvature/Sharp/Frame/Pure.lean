import Curvature.Sharp.Frame.RealIso

/-!
# Real list sections inside the complexified bundle

In the orthonormal coordinates a pure real section is obtained
by the canonical real embedding. The connection preserves this
embedding before passing to equivalence classes.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} (L : Leaf K)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

theorem pureSection_cov (f : X → ListSpace r) (x : X) (i : Fin 2) :
    (L.bundle r).cov (L.pureSection f) x i = embed (L.derivative f x (axis i)) := by
  rw [pureSection,Heat.Plane.BundleData.cov,Heat.Plane.BundleData.along,
    Heat.Plane.BundleData.re_complex,Heat.Plane.BundleData.im_complex,(L.bundle r).D.zero]
  change ofPair (L.derivative f x (axis i)) 0 = _
  simp [Complexified.ofPair]

def pureSection_linear (r : ℕ) : (X → ListSpace r) →ₗ[ℝ] (L.bundle r).Section where
  toFun := L.pureSection
  map_add' f g := by
    funext x
    rw [Pi.add_apply,L.pureSection_apply,L.pureSection_apply,L.pureSection_apply]
    exact map_add (embed (E := ListSpace r)) _ _
  map_smul' t f := by
    funext x
    rw [Pi.smul_apply,L.pureSection_apply,L.pureSection_apply]
    exact map_smul (embed (E := ListSpace r)) t _

end Leaf
end Curvature.Sharp.Frame
