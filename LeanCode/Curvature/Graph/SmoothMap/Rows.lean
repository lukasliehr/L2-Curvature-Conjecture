import Curvature.Graph.SmoothMap.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# First-jet coefficient classes on one label patch

For `st:fd030-3:smooth-map`, it suffices to control the coefficient
after multiplication by a fixed linear factor. The three factors
are the weak Hessian, the variation of the height, and its slope.
This convention treats all three rows with one calculus argument,
including the weighted L⁶ times L³ contribution in the last row.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}

/-- Cache the nested operator-space structures used in the Hessian slot. -/
@[reducible] scoped instance slopeGroup : NormedAddCommGroup Slope := inferInstance
@[reducible] scoped instance slopeSpace : NormedSpace ℝ Slope := inferInstance
@[reducible] scoped instance hessGroup : NormedAddCommGroup Hess := inferInstance
@[reducible] scoped instance hessSpace : NormedSpace ℝ Hess := inferInstance

structure Admissible (j : Input P β E C) (U : Set E) (V : Set Jet) (R : ℝ) : Prop where
  openU : IsOpen U
  convexU : Convex ℝ U
  zero : 0 ∈ U
  openV : IsOpen V
  convexV : Convex ℝ V
  permitted (z : E) (hz : z ∈ U) (x : X) (hx : x ∈ P.D) : j.e z x ∈ V
  bound (z : E) (hz : z ∈ U) : ‖z‖ ≤ R

structure Factor (P : Patch) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  val : E → X → B
  measurable (z : E) : AEStronglyMeasurable (val z) P.μ
  add (u v : E) : val (u+v) =ᵐ[P.μ] val u + val v
  smul (t : ℝ) (u : E) : val (t • u) =ᵐ[P.μ] t • val u

namespace Input
variable (j : Input P β E C)

def height : Factor P E ℝ where
  val z x := (j.e z x).1
  measurable z := (j.e_cont z).fst.aestronglyMeasurable P.D.isOpen.measurableSet
  add u v := (ae_restrict_mem P.D.isOpen.measurableSet).mono fun _ hx =>
    congrArg Prod.fst (j.e_add u v hx)
  smul t u := (ae_restrict_mem P.D.isOpen.measurableSet).mono fun _ hx =>
    congrArg Prod.fst (j.e_smul t u hx)

def slope : Factor P E Slope where
  val z x := (j.e z x).2
  measurable z := (j.e_cont z).snd.aestronglyMeasurable P.D.isOpen.measurableSet
  add u v := (ae_restrict_mem P.D.isOpen.measurableSet).mono fun _ hx =>
    congrArg Prod.snd (j.e_add u v hx)
  smul t u := (ae_restrict_mem P.D.isOpen.measurableSet).mono fun _ hx =>
    congrArg Prod.snd (j.e_smul t u hx)

def curvature : Factor P E Hess where
  val := j.Q
  measurable z := (j.Q_mem z).2.1
  add := j.Q_add
  smul := j.Q_smul

end Input

/-- Boundedness in the target norm, uniformly over permitted jets.
The majorant can depend on the input direction h and the derivative
order. It must dominate every point on a segment simultaneously. -/
structure Row (P : Patch) (β : ℝ) (V : Set Jet) (r : Factor P E B)
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (K : ℕ → ℝ) where
  b : X → Jet → B →L[ℝ] G
  smooth : ContDiffOn ℝ ∞ (Function.uncurry b) ((P.D : Set X) ×ˢ V)
  nonneg : ∀ n, 0 ≤ K n
  estimate (n : ℕ) (h : E) : ∃ m : X → ℝ, P.Mem β 2 m ∧
    P.size β 2 m ≤ ENNReal.ofReal (K n) * ‖h‖ₑ ∧
    ∀ x ∈ P.D, ∀ v ∈ V, ‖iteratedFDeriv ℝ n (b x) v‖ * ‖r.val h x‖ ≤ m x

/-- Pointwise hypotheses from the graph coefficient calculation.
The input bounds `K` include both the coefficient and envelope
constants. Each order has its own pair of majorants. -/
structure Coefficients (P : Patch) (β : ℝ) (V : Set Jet) (K : ℕ → ℝ)
    (A : X → Jet → Hess →L[ℝ] ℝ) (B : X → Jet → ℝ) : Prop where
  one : ∀ n, 1 ≤ K n
  leading : ContDiffOn ℝ ∞ (Function.uncurry A) ((P.D : Set X) ×ˢ V)
  lower : ContDiffOn ℝ ∞ (Function.uncurry B) ((P.D : Set X) ×ˢ V)
  zero : ∀ x ∈ P.D, B x 0 = 0
  leadingBound (n : ℕ) (x : X) (hx : x ∈ P.D) (v : Jet) (hv : v ∈ V) :
    ‖iteratedFDeriv ℝ n (A x) v‖ ≤ K n
  timeBound (n : ℕ) : ∃ m : X → ℝ, P.Mem β 2 m ∧ P.size β 2 m ≤ ENNReal.ofReal (K (n+1)) ∧
    ∀ x ∈ P.D, ∀ v ∈ V, ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ (B x) z (1,0)) v‖ ≤ m x
  slopeBound (n : ℕ) : ∃ m : X → ℝ, P.Mem β 6 m ∧ P.size β 6 m ≤ ENNReal.ofReal (K (n+1)) ∧
    ∀ x ∈ P.D, ∀ v ∈ V, ‖iteratedFDeriv ℝ (n+1) (B x) v‖ ≤ m x

end Curvature.Graph.SmoothMap
