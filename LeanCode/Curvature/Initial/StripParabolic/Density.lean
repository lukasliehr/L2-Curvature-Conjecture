import Curvature.Initial.StripParabolic.Slice
import Curvature.Initial.IncomingMultipliers.Action
import Curvature.Initial.GraphMeasures.Density

/-!
# Small multiplier norm for the volume defect

Apply the two-dimensional determinant expansion to the inverse
induced metric. The uniform upper bound on the density converts
the result back to ρ−1. Its partial derivatives have the same
half-order sizes as those of ρ.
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

open Matrix
open scoped Matrix.Norms.Frobenius
open RicciCoordinates (Mat)
open Parabolic.Graph (Field metric)
open IncomingMultipliers (Bound Result embed)
open Continuity (rho)

theorem determinant {G : Mat 2} {K δ : ℝ} (h : ∀ i j, |G i j| ≤ K)
    (e : ∀ i j, |(G - 1) i j| ≤ K * δ) :
    |G.det - 1| ≤ ((2*K+1)*K)*δ := by
  have ha := e 0 0
  have hb := e 1 1
  have hc := e 0 1
  simp only [Matrix.sub_apply,Matrix.one_apply,if_true,Fin.zero_ne_one,if_false,sub_zero]
    at ha hb hc
  rw [Matrix.det_fin_two,show G 0 0 * G 1 1 - G 0 1 * G 1 0 - 1 =
    (G 0 0 - 1)*G 1 1 + (G 1 1 - 1) - G 0 1 * G 1 0 by ring]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  have hk := (abs_nonneg _).trans ha
  refine (add_le_add (add_le_add (mul_le_mul ha (h 1 1) (abs_nonneg _) hk) hb)
    (mul_le_mul hc (h 1 0) (abs_nonneg _) hk)).trans_eq ?_
  ring

def densityCost (K : ℝ) := 16 * ((2*K+1)*K)

def defectCost (K : ℝ) := PlanarMultipliers.constant * (densityCost K + K)

variable {r d ε K s : ℝ} {g : Field} {f dt : Label → ℝ}
    (h : GraphMeasures.Data r g f dt) (hm : Result r d ε g f dt K)
    (hk : 1 ≤ K) (hε : 0 ≤ ε) (hs : s ∈ times r)

include h hm hs in
theorem density_error (y : Plane) :
    |rho g f (s,y) - 1| ≤ densityCost K * (d^2 * ε) := by
  let G := metric g f (s,y)
  let R := rho g f (s,y)
  have hg : G.PosDef := Parabolic.Graph.gamma_positive (h.definite _) _
  have hr : R^2 = G.det := Real.sq_sqrt hg.det_pos.le
  obtain ⟨hl,hu⟩ := h.rho_bounds (s,y) ⟨hs,trivial⟩
  have h₀ : 0 ≤ R := by unfold R; linarith
  have h₁ : R^2 ≤ 16 := by nlinarith [show R ≤ 4 from hu]
  have hd : |(G⁻¹).det - 1| ≤ (2*K+1)*K*(d^2*ε) :=
    determinant (fun i j => (hm.gamma_inv s hs i j).sup y) (fun i j => (hm.A s hs i j).sup y)
  have he : R^2 * ((G⁻¹).det - 1) = 1 - R^2 := by
    rw [Matrix.det_nonsing_inv,hr,mul_sub,Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),mul_one]
  calc
    |R-1| ≤ |R-1| * (R+1) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ = R^2 * |(G⁻¹).det - 1| := by
      conv_lhs => rhs; rw [← abs_of_nonneg (by positivity : 0 ≤ R+1)]
      rw [← abs_mul,mul_comm (R-1),← sq_sub_sq,one_pow,abs_sub_comm,← he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ ≤ _ := (mul_le_mul h₁ hd (abs_nonneg _) (by norm_num)).trans_eq (by unfold densityCost; ring)

include h hm hs hk hε in
theorem density_defect :
    Bound (fun y => rho g f (s,y) - 1) (defectCost K * (d^2 * ε)) (K * (d^2 * ε)) := by
  have hp := zero_lt_one.trans_le hk
  let m := fun y => rho g f (s,y)
  have he := hm.rho s hs
  rw [defectCost,mul_assoc,add_mul]
  refine IncomingMultipliers.bound_of_parts (he.smooth.sub contDiff_const)
    (by unfold densityCost; positivity) (by positivity) (density_error h hm hs) ?_
  have hd (i : Fin 2) : part i (embed (fun y => m y - 1)) = part i (embed m) := by
    funext y
    have hh : embed (fun y => m y - 1) = fun z => embed m z - 1 := by
      funext z
      simp [embed]
    rw [hh,part,part,fderiv_sub_const]
  exact (Finset.sum_congr rfl fun i _ => congrArg (size (1/2)) (hd i)).trans_le he.parts

end Curvature.Initial.StripParabolic
