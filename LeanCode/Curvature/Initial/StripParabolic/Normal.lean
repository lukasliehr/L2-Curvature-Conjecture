import Curvature.Initial.StripParabolic.Divergence

/-!
# Inverse labels and normal differentiation

The normal derivative is the differential of the scalar in the
inverse image of the geometric normal. This uses the directional
derivative within the actual time strip at either endpoint.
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


def N (r : ℝ) (g : Field) (f dt p : Label → ℝ) (w : Label) :=
  Continuity.cartesian r f dt p (Parabolic.Graph.normal g f w) w

def L (r : ℝ) (g : Field) (f dt p : Label → ℝ) (w : Label) :=
  N r g f dt p w - (a g f dt w)⁻¹ * leaf g f p w

def V (g : Field) (f dt : Label → ℝ) (i : Fin 2) (w : Label) := -B g f dt w i

def space (i : Fin 2) (p : Label → ℝ) (w : Label) := partialY i (fun z => p (w.1,z)) w.2

def drift (g : Field) (f dt p : Label → ℝ) (w : Label) :=
  ∑ i, V g f dt i w * space i p w

def time (r : ℝ) (p : Label → ℝ) := jet r p [none]

variable {r s : ℝ} {g : Field} {f dt p : Label → ℝ}
    (h : GraphMeasures.Data r g f dt) (hp : Data r p) {w : Label} (hw : w ∈ box r)

include h hw in
theorem lapse_pos : 0 < a g f dt w := (by norm_num : (0:ℝ) < 3/4).trans_le (h.lapse w hw).1

include h in
theorem direction (w : Label) : Continuity.direction f dt w (Parabolic.Graph.normal g f w) =
    ((a g f dt w)⁻¹,horizontal (Parabolic.Graph.normal g f w)) := by
  have he := Parabolic.Graph.form_N_self (h.definite (Φ f w)) (slope f w)
  rw [Parabolic.Graph.form_N (h.definite _),
    ← div_eq_inv_mul,(div_eq_iff (Parabolic.Graph.W_pos (h.definite _) _).ne'),one_mul] at he
  rw [Continuity.direction,Parabolic.Graph.normal,he,a,inv_div,div_eq_mul_inv,mul_comm]
  rfl

theorem differential (F : Label →L[ℝ] ℝ) (b : ℝ) (v : Plane) :
    F (b,v) = b * F (1,0) + ∑ i, v i * F (0,axis i) := by
  let U := F.comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have he : F (0,v) = ∑ i, v i * F (0,axis i) := by
    have hh := congrArg U (Sobolev.sum_coord_axis v)
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    exact hh.symm
  rw [← he,show (b,v) = b • ((1:ℝ),(0:Plane)) + (0,v) by ext <;> simp,map_add,map_smul,smul_eq_mul]

include hp hw in
theorem space_jet (i : Fin 2) : space i p w = jet r p [some i] w :=
  hp.slice_space [] hw.1 _ _

include h hp hw in
theorem normal_eq :
    N r g f dt p w = (a g f dt w)⁻¹ * (time r p w - drift g f dt p w) := by
  rw [N,Continuity.cartesian,direction h,differential,drift,mul_sub,Finset.mul_sum]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [space_jet hp hw,V,B,PiLp.smul_apply,smul_eq_mul,neg_mul,mul_neg,neg_neg,
    mul_assoc (a g f dt w),inv_mul_cancel_left₀ (lapse_pos h hw).ne']
  rfl

end Curvature.Initial.StripParabolic
