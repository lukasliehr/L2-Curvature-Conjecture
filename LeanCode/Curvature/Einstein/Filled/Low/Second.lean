import Curvature.Einstein.Filled.Low.Spatial
import Curvature.Einstein.Filled.Ordered

/-!
# Weighted full second spacetime array

The solved equation transfers the weight to the time derivative of U
using the weighted L⁶ and the unweighted L³ bounds. Reading the
innermost letter from the state recovers every second derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled.Low

open EndWaves.Transfer (Window Bound stateRow metricRow velocity)
open Iteration (Domain size)
open Weighted (weight)
open Sobolev (classicalGradient axis S₃)
open Ordered (Word array)

def timeCost (Λ L C : ℝ) :=
  max 1 (StateEquation.C₁ Λ) *
    (5*C + S₃ * (5*C+1) * (Weighted.euclideanConstant.toReal*L))

def secondCost (Λ L C : ℝ) := 16 * (timeCost Λ L C + 5*C)

variable {T t Λ L C M : ℝ} {g : X → Sym 4} (h : Window Λ L T g) (d : Base T M g)
local notation "I" => Icc (-T) T
include h

theorem array_letter (ht : t ∈ I) (x : Domain) (w : Word 2) :
    array 2 g t x w = Reduction.row (w 1)
      (fderiv ℝ (StateEquation.state g) (point t x) (axis (w 0))) := by
  have he : List.ofFn w = [w 0,w 1] := by simp [List.ofFn_succ]
  apply Reduction.decode.injective
  change Reduction.decode (entryEquiv 4 (Sobolev.directional ((List.ofFn w).map axis) g
    (point t x))) = _
  rw [he]
  exact ((entryEquiv 4).symm_apply_apply _).trans
    (Ordered.decode_word h.domain h.smooth [w 0] (w 1) (h.slab _ ht x)).symm

theorem letter_bound (ht : t ∈ I) (x : Domain) (w : Word 2) :
    ‖(weight • array 2 g t) x w‖ ≤
      ‖(weight • velocity g t) x‖ + ‖(weight • EndWaves.Transfer.gradient g t) x‖ := by
  rw [Pi.smul_apply',PiLp.smul_apply,array_letter h ht]
  rw [← map_smul]
  refine (Reduction.row_le _ _).trans ?_
  cases he : w 0 using Fin.cases with
  | zero => exact le_add_of_nonneg_right (norm_nonneg _)
  | succ i =>
    have hh := congrArg (fun y : StateEquation.Gradient => y i) (h.gradient_eq ht x)
    change fderiv ℝ (StateEquation.state g) (point t x) (axis i.succ) =
      EndWaves.Transfer.gradient g t x i at hh
    rw [hh]
    exact (PiLp.norm_apply_le ((weight • EndWaves.Transfer.gradient g t) x) i).trans
      (le_add_of_nonneg_left (norm_nonneg _))

theorem second_continuous (ht : t ∈ I) : Continuous (array 2 g t) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Word 2 => Reduction.E)).comp
  apply continuous_pi
  intro w
  exact (entryEquiv 4).continuous.comp
    (EndWaves.Transfer.slice_smooth h.domain (Ordered.word_smooth h.domain h.smooth
      (List.ofFn w)) (h.slab t ht)).continuous

include d

theorem velocity_weight (hc : Energy Λ L C) (hC : 1 ≤ C) (ht : t ∈ I) :
    Bound 2 (weight • velocity g t) (timeCost Λ L C * M) := by
  haveI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  let A := max 1 (StateEquation.C₁ Λ)
  have ha : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hp := (weighted_six h d hc hC ht).norm.mul (h.state_six ht).2.norm 2
  have hd := ((spatial_weight h d hc hC ht).norm.add hp (by norm_num)).scale ha
  have hs := Weighted.weight_smooth.continuous.smul (h.velocity_smooth ht).continuous
  refine (hd.dominate hs.aestronglyMeasurable (fun x => ?_)).mono ?_
  · refine le_trans ?_ (Real.le_norm_self _)
    change ‖weight x • velocity g t x‖ ≤ A *
      (‖weight x • EndWaves.Transfer.gradient g t x‖ +
        ‖weight x • stateRow g t x‖ * ‖stateRow g t x‖)
    rw [norm_smul,norm_smul,norm_smul]
    have hv := (h.equation ht x).2.2
    exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right
      (le_max_right 1 _) (by positivity))) (norm_nonneg (weight x))).trans_eq (by unfold A; ring)
  · unfold timeCost A
    exact le_of_eq (by ring)

theorem second_weight (hc : Energy Λ L C) (hC : 1 ≤ C) (ht : t ∈ I) :
    Bound 2 (weight • array 2 g t) (secondCost Λ L C * M) := by
  have hh := (velocity_weight h d hc hC ht).norm.add
    (spatial_weight h d hc hC ht).norm (by norm_num)
  have hs := Weighted.weight_smooth.continuous.smul (second_continuous h ht)
  let f := weight • array 2 g t
  have hb (w : Word 2) := hh.dominate (g := fun x => f x w)
    (((Ordered.project w).continuous.comp hs).aestronglyMeasurable)
    (fun x => (letter_bound h ht x w).trans (Real.le_norm_self _))
  have hl := Bound.finite_sum (fun w => (hb w).norm) (by norm_num)
  refine (hl.dominate hs.aestronglyMeasurable (fun x => ?_)).mono ?_
  · apply le_trans _ (Real.le_norm_self _)
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  · rw [show Fintype.card (Word 2) = 16 by simp [Word]]
    unfold secondCost
    exact le_of_eq (by push_cast; ring)

end Curvature.Einstein.Filled.Low
