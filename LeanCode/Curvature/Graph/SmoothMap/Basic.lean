import Curvature.Graph.Spaces.Arrays
import Curvature.Graph.ExactH.Basic

/-!
# Label jets for the smooth graph map

For `st:fd030-3:smooth-map`, the first jet is a continuous
pointwise representative on the label patch. The Hessian is a
measurable representative only, with linearity on the quotient.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)

abbrev Jet := ℝ × Slope

def radius (T p C : ℝ) := min (T/4) p / C

def jetDomain (T p : ℝ) := {v : Jet | |v.1| < T ∧ ‖v.2‖ < p}

theorem jetDomain_open (T p : ℝ) : IsOpen (jetDomain T p) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

theorem jetDomain_convex (T p : ℝ) : Convex ℝ (jetDomain T p) := by
  have he : jetDomain T p = Metric.ball (0:ℝ) T ×ˢ Metric.ball (0:Slope) p := by
    ext x
    simp [jetDomain,Metric.mem_ball,Real.norm_eq_abs]
  rw [he]
  exact (convex_ball _ _).prod (convex_ball _ _)

structure Input (P : Patch) (β : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) where
  e : E → X → Jet
  Q : E → X → Hess
  one : 1 ≤ C
  e_cont (z : E) : ContinuousOn (e z) P.D
  e_add (u v : E) : EqOn (e (u+v)) (e u + e v) P.D
  e_smul (t : ℝ) (u : E) : EqOn (e (t • u)) (t • e u) P.D
  e_bound (u : E) : ∀ x ∈ P.D, ‖e u x‖ ≤ C * ‖u‖
  slope_three (u : E) : eLpNorm (fun x => (e u x).2) 3 P.μ ≤ ENNReal.ofReal C * ‖u‖ₑ
  Q_add (u v : E) : Q (u+v) =ᵐ[P.μ] Q u + Q v
  Q_smul (t : ℝ) (u : E) : Q (t • u) =ᵐ[P.μ] t • Q u
  Q_mem (u : E) : P.Mem β 2 (Q u)
  Q_bound (u : E) : P.size β 2 (Q u) ≤ ENNReal.ofReal C * ‖u‖ₑ

namespace Input
variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Input P β E C)

theorem e_zero {x : X} (hx : x ∈ P.D) : j.e 0 x = 0 := by
  simpa only [zero_smul,Pi.zero_apply] using j.e_smul 0 0 hx

theorem Q_zero : j.Q 0 =ᵐ[P.μ] 0 := by
  have h := j.Q_add 0 0
  rw [zero_add] at h
  filter_upwards [h] with x hx
  change j.Q 0 x = j.Q 0 x + j.Q 0 x at hx
  change j.Q 0 x = 0
  ext v w
  have hh : j.Q 0 x v w = j.Q 0 x v w + j.Q 0 x v w :=
    congrArg (fun t : Hess => t v w) hx
  change j.Q 0 x v w = 0
  linarith

def localExpression (A : X → Jet → Hess →L[ℝ] ℝ) (B : X → Jet → ℝ) (z : E) (x : X) :=
  A x (j.e z x) (j.Q z x) + B x (j.e z x)

def linearExpression (A : X → Jet → Hess →L[ℝ] ℝ) (B : X → Jet → ℝ) (z : E) (x : X) :=
  A x 0 (j.Q z x) + fderiv ℝ (B x) 0 (j.e z x)

end Input
end Curvature.Graph.SmoothMap
