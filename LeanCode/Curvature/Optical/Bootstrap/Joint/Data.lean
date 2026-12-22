import Curvature.Optical.Bootstrap.Joint.Operator.Basic
import Curvature.Optical.Bootstrap.Resolvent.Result
import Curvature.Optical.Bootstrap.Scalar.Defect
import Curvature.Optical.Bootstrap.GraphPair.Real

/-!
# Known and linear inputs of the joint equation

For `st:fd112-2:mass`, keep the two operators and the primitive
derivatives from the actual decompositions, together with the given
real scalar pair. All scalar-pair operations use the same ordering.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time Q primitive)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy M)
open Resolvent (Slab mixed gradient)
open Sobolev (Gradient L2Class)
open Planar.Euclidean (Output)
open Planar.Bands (realFourier)
open Integrated (term)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V W E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

structure Inputs (K : ℝ) where
  one : 1 ≤ K
  Pχ : PlaneEvent → Grad 2
  Gχ : PlaneEvent → Grad 2
  dχ : Slab s (Grad 2)
  Tχ : ShearMap s
  chi : Resolvent.Result A (A.setting.list A.setting.χ) (A.setting.list A.w) K Pχ Gχ dχ Tχ
  Pζ : PlaneEvent → Grad 1
  Gζ : PlaneEvent → Grad 1
  dζ : Slab s (Grad 1)
  Tζ : TorsionMap s
  zeta : Resolvent.Result A (A.setting.list A.setting.zeta) A.mass K Pζ Gζ dζ Tζ
  W : PlaneEvent → X
  E : PlaneEvent → X
  pair : Hodge.WeakTime s W (GraphPair.scalarDatum A - E)
  bound : energy s W + mixed C s E ≤ ENNReal.ofReal (K*η)

variable {K : ℝ} (I : Inputs A K)

def actual : System s :=
  (I.chi.last.toLp _,I.zeta.last.toLp _)

def knownTrace :=
  -(2:ℝ) • term Trace.contract (A.setting.list A.H) (I.dχ + I.Gχ) -
    term Trace.scale A.tau (A.setting.list (A.setting.Dt A.setting.Pd) + A.setting.list A.setting.Gd) +
    term Trace.scale.flip (A.setting.list (BroadFace.Chart.dP A.setting.n)) (Trace.quadratic A)

def knownMass :=
  -(4:ℝ) • term Mass.pairGrad (A.setting.list A.H) (I.dζ + I.Gζ) -
    (2:ℝ) • term Mass.pairRho A.tau ((GraphPair.scalarDatum A - I.E) + I.E) +
    (4:ℝ) • term Mass.pairGrad (A.setting.list A.H) (Mass.dnZeta A) -
    (4:ℝ) • term Mass.pairGrad (A.setting.n • A.setting.list A.H) (Mass.zetaSquare A) +
    term (innerSL ℝ) (A.setting.n • A.setting.list A.H) (Mass.tauBarH A) +
    term Mass.product (A.setting.n * A.tau) (Mass.hatPair A) -
    term Mass.product (A.setting.n * A.tau) (Mass.quadratic A)

end Curvature.Optical.Bootstrap.Joint
