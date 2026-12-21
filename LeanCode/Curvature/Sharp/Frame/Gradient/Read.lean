import Curvature.Sharp.Frame.Gradient.Approximation
import Curvature.Sharp.Frame.Core

/-!
# Reading a covector in the coordinate direction

The geometric Hilbert space uses the orthonormal coframe for its
Borel coordinates. Undo this frame pointwise before evaluating at
a coordinate vector. On compact tests this gives the actual
covariant derivative of the list.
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

open Sobolev (Hs)

abbrev Raw (L : Leaf K) (r : ℕ) := Heat.Plane.Rows (L.bundle r).ModelC

def decode (r : ℕ) (x : X) (i : Fin 2) (z : L.Raw r) : ListSpace r :=
  Complexified.realPart ((L.bundle r).V x) ((((L.bundle r).formCoords L.P).iso x).symm z i)

theorem decode_continuous (r : ℕ) (x : X) (i : Fin 2) : Continuous (L.decode r x i) :=
  (Complexified.realPart ((L.bundle r).V x)).continuous.comp
    ((continuous_apply i).comp ((((L.bundle r).formCoords L.P).iso x).symm.toContinuousLinearEquiv.continuous))

def coord (w : L.Covectors r) (x : X) (i : Fin 2) := L.decode r x i (w.val x)

theorem coord_lift (f : Test r) :
    ∀ᵐ x ∂volume, ∀ i, L.coord (L.gradient₁ r (L.lift f)) x i = L.derivative f x (axis i) := by
  let B := L.bundle r
  let z := B.testDeriv (L.test f)
  apply L.P.ae_iff.mp
  filter_upwards [B.formTestClassLp_ae L.P 2 z] with x hx
  intro i
  have he : (((B.formCoords L.P).iso x).symm (B.formTestClass L.P z x)) = z.val x :=
    (congrArg ((B.formCoords L.P).iso x).symm hx).trans (LinearEquiv.symm_apply_apply _ _)
  have he' : ((B.formCoords L.P).iso x).symm (B.formTestClass L.P z x) i =
      embed (L.derivative f x (axis i)) := (congrFun he i).trans (L.derivative_test f x i)
  exact (congrArg (Complexified.realPart _) he').trans (Complexified.realPart_embed _)

theorem gradient_test (f : Test r) :
    ∀ᵐ x ∂volume, ∀ i,
      Physical.grad (L.euclidean f) x i =
        L.coord (L.gradient₁ r (L.lift f)) x i +
          L.coefficients r x (Hs.realPhysical zero_le_one (L.euclidean f) x) (axis i) := by
  filter_upwards [L.coord_lift f,L.euclidean_ae f,Physical.classical f.contDiff
    (L.euclidean_ae f)] with x hw hx hg
  intro i
  rw [hg i,hw i,hx,L.derivative_apply,L.coefficients_apply,sub_add_cancel]

end Leaf
end Curvature.Sharp.Frame
