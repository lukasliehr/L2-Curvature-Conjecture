import Curvature.Initial.ForcedStrip.LapseVariation.Source
import Curvature.Initial.ForcedStrip.Levels.Hessian

/-!
# Spatial derivatives of the varying lapse

In `st:initial-angular:first-variation-lemma` and
`st:initial-angular:second-lemma` variation commutes with the ambient
Hessian. Its connection coefficients and the metric trace depend only
on the fixed physical point.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)
open Continuity (frame)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} {f : Ambient → ℝ}

namespace Datum

variable (H : Datum T CL ε g k F) (d : Direction w) (hx : x ∈ F.inside w)
include H hx

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "Dₓ" => fderivWithin ℝ

theorem hessian_lapse_jet :
    Jet (fun t => F.hessian g (d.arc t) (F.a g (d.arc t)) x) (F.hessian g w a x)
      (F.hessian g w v x) (F.hessian g w b x) := by
  let G := fun z => F.gradScalar g z (F.a g z)
  have hg : JointRegular F G := H.inverse.joint_grad_a H.ambient
  have hh := hg.differential_jet H d hx
  have h₁ : EqOn (F.variation w d G 1) (F.gradScalar g w v) (F.S w) :=
    fun _ hy => (H.variation_grad_a d hy).1
  have h₂ : EqOn (F.variation w d G 2) (F.gradScalar g w b) (F.S w) :=
    fun _ hy => (H.variation_grad_a d hy).2
  rw [fderivWithin_congr h₁ (h₁ hx.1),fderivWithin_congr h₂ (h₂ hx.1)] at hh
  have hΓ := (H.grad_a_jet d hx).linear (Chart.christoffel (field g) x).flip
  exact (hh.add hΓ).linear (G := Chart.Form Ambient)
    (ContinuousLinearMap.compL ℝ Ambient Ambient (Ambient →L[ℝ] ℝ)
      (form (g x)))

theorem laplace_lapse_jet :
    Jet (fun t => F.laplace g (d.arc t) (F.a g (d.arc t)) x) (F.laplace g w a x)
      (F.laplace g w v x) (F.laplace g w b x) := by
  exact ((H.hessian_lapse_jet d hx).linear
    (ContinuousLinearMap.compL ℝ Ambient (Ambient →L[ℝ] ℝ) Ambient
      (form (g x)).inverse)).linear Chart.traceL

theorem normal_lapse_jet :
    Jet (fun t => F.nScalar g (d.arc t) (F.a g (d.arc t)) x)
      (F.nScalar g w a x) (Dₓ a (F.S w) x (W x) + F.nScalar g w v x)
      (Dₓ a (F.S w) x (Z x) + 2 * Dₓ v (F.S w) x (W x) + F.nScalar g w b x) := by
  have hh := ((H.inverse.joint_a H.ambient).differential_jet H d hx).apply
    (H.normal_jet d hx)
  change Jet _ _ (Dₓ v (F.S w) x (N x) + Dₓ a (F.S w) x (W x))
    (Dₓ b (F.S w) x (N x) + (2:ℝ) • Dₓ v (F.S w) x (W x) + Dₓ a (F.S w) x (Z x)) at hh
  rw [smul_eq_mul] at hh
  simp only [F.nScalar_eq H.ambient.data.positive]
  convert hh using 1 <;> ring

end Datum
end Curvature.Initial.ForcedStrip
