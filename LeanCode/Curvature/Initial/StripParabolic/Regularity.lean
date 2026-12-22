import Curvature.Initial.StripParabolic.Asymptotic

/-!
# Decaying jets of the graph normal and source terms

Recover the leaf Laplacian as the reciprocal density times the
two ordinary derivatives of the flux. All coefficients in this
formula have bounded mixed jets on the individual prefix.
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


variable {r : ℝ} {g : Field} {f dt p : Label → ℝ} (hp : Data r p)

theorem sub {q : Label → ℝ} (u : Data r p) (v : Data r q) : Data r (p-q) := by
  have hn : Bounded r (fun _ => (-1:ℝ)) :=
    fast_bounded u.lower isOpen_univ (subset_univ _) contDiffOn_const
      (GraphExtension.Decay.Fast.const _)
  exact equivalent (add u (mul hn v)) fun w _ => by simp [sub_eq_add_neg]

theorem two {a : Fin 2 → Label → ℝ} (ha : ∀ i, Data r (a i)) :
    Data r (fun w => ∑ i, a i w) := by
  simp only [Fin.sum_univ_two]
  exact add (ha 0) (ha 1)

include hp

theorem space_data (i : Fin 2) : Data r (space i p) :=
  equivalent (differentiate hp [some i]) fun _ hw => space_jet hp hw i

variable (h : GraphMeasures.Data r g f dt) (hj : Jets r g f dt)
include hj

theorem vector_data (i : Fin 2) : Data r (vector g f p i) :=
  mul hj.density (two (a := fun j => (fun w => (metric g f w)⁻¹ i j) * space j p)
    fun j => mul (hj.metric i j) (space_data hp j))

theorem drift_data : Data r (drift g f dt p) :=
  two (a := fun i => V g f dt i * space i p) fun i => mul (hj.drift i) (space_data hp i)

include h

theorem normal_data : Data r (N r g f dt p) :=
  equivalent (mul hj.lapse (sub (differentiate hp [none]) (drift_data hp hj)))
    fun _ hw => normal_eq h hp hw

theorem leaf_data : Data r (leaf g f p) := by
  have hv := two (a := fun i => space i (vector g f p i))
    (fun i => space_data (vector_data hp hj i) i)
  apply equivalent (mul hj.reciprocal hv)
  rintro ⟨s,y⟩ hw
  have hρ := (show (0:ℝ) < 1/2 by norm_num).trans_le (h.rho_bounds _ hw).1
  change _ = (rho g f (s,y))⁻¹ * ∑ i, partialY i (fun z => vector g f p i (s,z)) y
  rw [← volume_laplace h hp hw.1 y,inv_mul_cancel_left₀ hρ.ne']

theorem source_data : Data r (L r g f dt p) :=
  sub (normal_data hp h hj) (mul hj.lapse (leaf_data hp h hj))

end Curvature.Initial.StripParabolic
