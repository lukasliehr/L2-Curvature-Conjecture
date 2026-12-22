import Curvature.Optical.Bootstrap.Joint.Iteration.Basic
import Curvature.Optical.Bootstrap.Joint.Trace
import Curvature.Optical.Bootstrap.Joint.Mass
import Curvature.Optical.Bootstrap.Integrated

/-!
# The two linear integrands for the joint estimate

In `st:fd112-2:mass` the integral operator uses the real maps fixed
by the two decompositions. Distinguish the estimate on all L² inputs
from the estimate on those with finite mixed sum.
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

structure Response (C : Cutoff) (s : ℝ) (f : System s → PlaneEvent → V) (B : ℝ≥0∞) : Prop where
  output : ∀ y, Output s (f y)
  measurable : ∀ y, AEStronglyMeasurable (f y) (slab s)
  add : ∀ x y, f (x+y) =ᵐ[slab s] f x + f y
  smul : ∀ (c : ℝ) y, f (c • y) =ᵐ[slab s] c • f y
  norm : ∀ y, eLpNorm (primitive s (f y)) 2 (slab s) ≤ B * ‖y‖ₑ
  fourier : ∀ y, size C y < ⊤ → realFourier C ⊤ s (primitive s (f y)) ≤ B * size C y

abbrev One := ListSpace 1
abbrev Two := ListSpace 2
abbrev Grad (r : ℕ) := Gradient 2 (ListSpace r)
abbrev ShearMap (s : ℝ) := Slab s One →L[ℝ] Slab s (Grad 2)
abbrev TorsionMap (s : ℝ) := Slab s ℝ →L[ℝ] Slab s (Grad 1)

def linearTrace (T : ShearMap s) (y : System s) :=
  -term Defect.contract (Trace.D₀ A) y.1 -
    (2:ℝ) • term Trace.contract (A.setting.list A.H) (T y.1)

def linearMass (T : TorsionMap s) (y : System s) :=
  -term Mass.product (A.setting.n * A.tau) y.2 +
    (2:ℝ) • term (innerSL ℝ) (A.setting.n • Mass.zetaDiff A) y.1 -
    (4:ℝ) • term Mass.pairGrad (A.setting.list A.H) (T y.2)

end Curvature.Optical.Bootstrap.Joint
