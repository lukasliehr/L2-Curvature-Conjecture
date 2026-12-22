import Curvature.Initial.StripParabolic.Regularity
import Curvature.Initial.StripParabolic.Estimate

/-!
# Complex Fourier form of the graph equation

The graph density multiplies the full scalar equation. The
subtracted identity matrix in the flux gives precisely the
flat Laplacian, with the time density kept outside derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open Parabolic.Graph (Field metric slope normal horizontal Φ)
open IncomingCoefficients (B)
open Continuity (rho a)
open MeasurableScale (Data jet)

open IncomingMultipliers (embed)

variable {r s : ℝ} {g : Field} {f dt p : Label → ℝ}
    (h : GraphMeasures.Data r g f dt) (hj : Jets r g f dt)
    (hp : Data r p) (hs : s ∈ times r)

include hp hs in
theorem part_cast (i : Fin 2) (y : Plane) :
    part i (slab (cast p) s) y = (space i p (s,y) : ℂ) := by
  have hd := ((hp.slice_smooth [] hs).differentiable (by simp) y).hasFDerivAt
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp y hd).fderiv (axis i)

include hp hs in
theorem time_cast (y : Plane) :
    slab (jet r (cast p) [none]) s y = (time r p (s,y) : ℂ) :=
  jet_cast hp [none] (show (s,y) ∈ box r from ⟨hs,trivial⟩)

include hp hs in
theorem drift_cast (g : Field) (f dt : Label → ℝ) (y : Plane) :
    (slice g f dt s).drift (slab (cast p) s) y = (drift g f dt p (s,y) : ℂ) := by
  simp only [Slice.drift,Finset.sum_apply,Pi.mul_apply,part_cast hp hs,drift,
    Complex.ofReal_sum,Complex.ofReal_mul]
  rfl

include hp hs in
theorem flux_cast (g : Field) (f dt : Label → ℝ) (i : Fin 2) :
    (slice g f dt s).flux (slab (cast p) s) i =
      slab (cast (vector g f p i)) s - part i (slab (cast p) s) := by
  funext y
  simp only [Slice.flux,Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,part_cast hp hs,
    slice,embed,slab,cast,vector,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_sub,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  fin_cases i <;> simp [Matrix.one_apply,space]

include h hj hp hs in
theorem divergence_cast (y : Plane) :
    (slice g f dt s).divergence (slab (cast p) s) y =
      (rho g f (s,y) : ℂ) * (leaf g f p (s,y) : ℂ) - flatLaplace (slab (cast p) s) y := by
  have hu (i : Fin 2) : part i ((slice g f dt s).flux (slab (cast p) s) i) y =
      (partialY i (fun z => vector g f p i (s,z)) y : ℂ) -
        part i (part i (slab (cast p) s)) y := by
    have h₁ := (cast_data (vector_data hp hj i)).slice_smooth [] hs
    have h₂ := BranchProducts.part_smooth i ((cast_data hp).slice_smooth [] hs)
    have h₃ : DifferentiableAt ℝ (slab (cast (vector g f p i)) s) y :=
      h₁.differentiable (by simp) y
    have h₄ : DifferentiableAt ℝ (part i (slab (cast p) s)) y := h₂.differentiable (by simp) y
    rw [flux_cast hp hs,part,fderiv_sub h₃ h₄,sub_apply]
    exact congrArg (· - part i (part i (slab (cast p) s)) y)
      (part_cast (vector_data hp hj i) hs i y)
  rw [← Complex.ofReal_mul,volume_laplace h hp hs y,Complex.ofReal_sum,flatLaplace]
  simp only [Slice.divergence,Finset.sum_apply,hu,Finset.sum_sub_distrib]

include h hp hs in
theorem normal_cast :
    slab (cast (N r g f dt p)) s = (slice g f dt s).inverse *
      (slab (jet r (cast p) [none]) s - (slice g f dt s).drift (slab (cast p) s)) := by
  funext y
  rw [Pi.mul_apply,Pi.sub_apply,drift_cast hp hs,time_cast hp hs]
  change (N r g f dt p (s,y) : ℂ) = _
  rw [normal_eq h hp (show (s,y) ∈ box r from ⟨hs,trivial⟩),Complex.ofReal_mul,Complex.ofReal_sub]
  rfl

include h hj hp in
theorem identities : Identities r (slice g f dt) (cast p) (cast (N r g f dt p))
    (cast (L r g f dt p)) := by
  refine ⟨fun _ ht => normal_cast h hp ht,?_⟩
  intro t ht
  funext y
  simp only [Slice.residual,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,divergence_cast h hj hp ht,
    time_cast hp ht,drift_cast hp ht]
  have hw : (t,y) ∈ box r := ⟨ht,trivial⟩
  have ha := lapse_pos h hw
  change _ = (rho g f (t,y) : ℂ) * ((a g f dt (t,y) : ℂ) * (L r g f dt p (t,y) : ℂ)) +
    ((1-rho g f (t,y) : ℝ) : ℂ) * _ + (rho g f (t,y) : ℂ) * _ + _
  rw [L,normal_eq h hp hw]
  push_cast
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring

end Curvature.Initial.StripParabolic
