import Curvature.Optical.Massive.Graph.Perturbation.Tests
import Curvature.Optical.Massive.Flat.Derivative

/-!
# The scalar first-order terms of the perturbation

At order zero transport multiplication on L² through Plancherel.
At order −1/2 use the planar multiplier on distribution classes.
The resulting estimates have the same dependence on both coefficient
norms.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph.Perturbation

open Sharp (X Cutoff)
open Sobolev Sobolev.VectorDistribution
open Initial.PlanarMultipliers (Action base_bound lift_action)
open Planar.Multiplier (coeff smooth)
open Sharp.Fractional (mulOp cost)

variable {m : X → ℝ} {M a : ℝ} (hm : ContDiff ℝ ∞ m)

include hm in
theorem at_zero (hb : ∀ x, |m x| ≤ M) :
    Nonempty (Action (coeff m) 0 M) := by
  have hc := Planar.Multiplier.bounded hm hb
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Planar.Multiplier.sup_bound hb)
  rw [ENNReal.toReal_ofReal hM,toReal_eLpNorm hc.1] at hn
  let e := Hs.zeroEquiv 2 ℂ
  let T := e.symm.toLinearEquiv.toLinearMap.comp ((mulOp hc).toLinearMap.comp e.toLinearEquiv.toLinearMap)
  refine lift_action hc le_rfl hM T (fun u => ?_) (fun u => ?_)
  · change ‖e.symm (mulOp hc (e u))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (base_bound hc _).trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq
      (by rw [LinearIsometryEquiv.norm_map]))
  rw [Hs.physical_zero,Hs.physical_zero]
  exact e.apply_symm_apply _

def scalarCost := 1 + 2 * cost (1/2)

theorem scalarCost_pos : 0 < scalarCost := by
  have hc := Sharp.Fractional.cost_pos (by norm_num : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1)
  unfold scalarCost
  positivity

variable (C : Cutoff)
include C in
include hm in
theorem scalar (ha : a = 0 ∨ a = -(1/2)) (hb : ∀ x, |m x| ≤ M)
    (hg : eLpNorm (fderiv ℝ m) 2 volume ≤ ENNReal.ofReal M) :
    Nonempty (Action (coeff m) a (scalarCost * M)) := by
  have hr : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hc := Sharp.Fractional.cost_pos hr
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  rcases ha with rfl | rfl
  · obtain ⟨A⟩ := at_zero hm hb
    exact A.enlarge (le_mul_of_one_le_left hM (le_add_of_nonneg_right (by positivity)))
  obtain ⟨A⟩ := Planar.Multiplier.both C hr hm hb hM hg (Or.inr rfl)
  exact A.enlarge (by unfold scalarCost; nlinarith)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]

omit [FiniteDimensional ℂ W] in
theorem derivative_dist (ha : a = 0 ∨ a = -(1/2)) (j : Fin 2) (u : Hs (a+1) 2 W) :
    complexInjection a (Flat.derivative a j u) =
      weakAxisL j (physical (order_nonneg ha) u) := by
  refine Subtype.ext (funext fun φ => ?_)
  rw [Flat.derivative_test, ← physical_injection (order_nonneg ha)]
  rfl

include C in
theorem weighted (ha : a = 0 ∨ a = -(1/2)) (hb : ∀ x, |m x| ≤ M)
    (hg : eLpNorm (fderiv ℝ m) 2 volume ≤ ENNReal.ofReal M) (j : Fin 2) :
    ∃ T : Hs (a+1) 2 W →L[ℂ] Hs a 2 W, ‖T‖ ≤ scalarCost * M ∧
      ∀ u, complexInjection a (T u) = weightedAxis j hm (physical (order_nonneg ha) u) := by
  obtain ⟨A⟩ := scalar hm C ha hb hg
  obtain ⟨B⟩ := Planar.Multiplier.lists (E := W) hm A
  refine ⟨B.op ∘L Flat.derivative a j, ?_, fun u => ?_⟩
  · apply le_trans _ B.bound
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    exact (B.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (Flat.derivative_bound a j u) (norm_nonneg _))
  refine Subtype.ext (funext fun φ => ?_)
  rw [ContinuousLinearMap.comp_apply, B.distribution, derivative_dist ha, weighted_test]
  rfl

end Curvature.Optical.Massive.Graph.Perturbation
