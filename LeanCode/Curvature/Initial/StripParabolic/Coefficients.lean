import Curvature.Initial.StripParabolic.Density
import Curvature.Initial.IncomingCoefficients.Basic

/-!
# Multipliers for the full divergence form

The signed horizontal drift is the negative of the incoming B.
The matrix perturbation is (ρ−1)γ⁻¹ + (γ⁻¹−I), so the small
factor occurs before taking the horizontal derivative.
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
open Parabolic.Graph (Field metric)
open IncomingMultipliers (Bound Result embed)
open IncomingCoefficients (A B)
open Continuity (rho a)

def slice (g : Field) (f dt : Label → ℝ) (s : ℝ) : Slice where
  a := embed fun y => a g f dt (s,y)
  inverse := embed fun y => (a g f dt (s,y))⁻¹
  rho := embed fun y => rho g f (s,y)
  error := embed fun y => 1 - rho g f (s,y)
  V i := embed fun y => -B g f dt (s,y) i
  J i j := embed fun y => rho g f (s,y) * (metric g f (s,y))⁻¹ i j -
    (1 : RicciCoordinates.Mat 2) i j

def coefficientCost (K : ℝ) :=
  max K (max (defectCost K) (defectCost K * K + K))

theorem coefficientCost_one {K : ℝ} (hk : 1 ≤ K) : 1 ≤ coefficientCost K :=
  hk.trans (le_max_left ..)

theorem acts {m : Plane → ℝ} {K J : ℝ} (h : Bound m K J) : Multiplies (embed m) K :=
  Multiplies.of_action ((abs_nonneg _).trans (h.sup 0))
    (Complex.ofRealCLM.contDiff.comp h.smooth) h.action

variable {r d ε K s : ℝ} {g : Field} {f dt : Label → ℝ}
    (h : GraphMeasures.Data r g f dt) (hm : Result r d ε g f dt K)
    (hk : 1 ≤ K) (hε : 0 ≤ ε) (hs : s ∈ times r)

include h hm hs hk hε in
theorem slice_bounds : (slice g f dt s).Bounds (coefficientCost K) (d^2 * ε) := by
  have hK : K ≤ coefficientCost K := le_max_left ..
  have hD : defectCost K ≤ coefficientCost K := (le_max_left ..).trans (le_max_right ..)
  have hJ : defectCost K * K + K ≤ coefficientCost K := (le_max_right ..).trans (le_max_right ..)
  have he := density_defect h hm hk hε hs
  have hp := mul_nonneg (sq_nonneg d) hε
  refine ⟨coefficientCost_one hk,hp,(acts (hm.lapse s hs)).enlarge hK,
    (acts (hm.lapse_inv s hs)).enlarge hK,(acts (hm.rho s hs)).enlarge hK,?_,?_,?_,?_⟩
  · have hh : (slice g f dt s).error = embed (fun y => -(rho g f (s,y) - 1)) := by
      funext y
      simp only [slice,embed,neg_sub]
    rw [hh]
    exact (acts he.neg).enlarge (mul_le_mul_of_nonneg_right hD hp)
  · intro i
    exact (acts (hm.B s hs i).neg).enlarge (mul_le_mul_of_nonneg_right hK hp)
  · intro i j
    have hh : (slice g f dt s).J i j =
        embed (fun y => rho g f (s,y) - 1) * embed (fun y => (metric g f (s,y))⁻¹ i j) +
          embed (fun y => A g f (s,y) i j) := by
      funext y
      simp only [slice,embed,A,Matrix.sub_apply,Pi.add_apply,Pi.mul_apply,
        Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    rw [hh]
    refine (((acts he).mul (acts (hm.gamma_inv s hs i j))).add (acts (hm.A s hs i j))).enlarge ?_
    exact (show _ = (defectCost K * K + K) * (d^2*ε) by ring).trans_le
      (mul_le_mul_of_nonneg_right hJ hp)
  · intro i j
    exact Complex.ofRealCLM.contDiff.comp
      (((hm.rho s hs).smooth.mul (hm.gamma_inv s hs i j).smooth).sub contDiff_const)

end Curvature.Initial.StripParabolic
