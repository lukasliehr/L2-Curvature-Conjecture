import Curvature.Initial.PlanarMultipliers.Components

/-!
# The endpoint with half-order partial derivatives

Second test in `st:fd062-2:multipliers`. In the term where the
derivative falls on m, the compact test function is the multiplier.
Recovery of the three-halves norm then uses both Cartesian partials.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.PlanarMultipliers
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sharp.PlaneSobolev (C)
open Horizontal.FourierDerivative (part recover)

def derivativeCost := firstConstant * (1 + C (1/2)) * (1 + (embed + 2))
def secondConstant := 1 + 2 * derivativeCost

theorem derivativeCost_nonneg : 0 ≤ derivativeCost := by
  have hh := four_pos
  have hp := zero_lt_one.trans_le firstConstant_one
  unfold derivativeCost embed
  positivity

theorem secondConstant_one : 1 ≤ secondConstant :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) derivativeCost_nonneg)

namespace Second
variable {m : Field} (H : Second m)
include H

theorem derivative (φ : Core) (i : Fin 2) :
    ∃ z : Horizontal (1/2), Represents (part i (m * ⇑φ)) z ∧
      ‖z‖ ≤ derivativeCost * secondCost m * ‖testMap (3/2) φ‖ := by
  obtain ⟨A⟩ := H.first.action (by norm_num : |(1:ℝ)/2| ≤ 1)
  obtain ⟨B⟩ := (test_second φ).first.action (by norm_num : |(1:ℝ)/2| ≤ 1)
  obtain ⟨u,hu,hu'⟩ := test_part φ i
  obtain ⟨v,hv⟩ := ForcedStrip.Norms.finite_iff.mp (H.parts i)
  have hv' := part_bound i hv
  have ha := A.positive (by norm_num) hu
  have hb := B.positive (by norm_num) hv
  refine ⟨A.op u + B.op v,represents (by norm_num) ?_,?_⟩
  · rw [map_add]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [physical (by norm_num) ha,physical (by norm_num) hb] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,hx,hy,part,
      fderiv_mul (H.regular.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x),
      add_apply,smul_apply,smul_eq_mul]
  have hc := zero_lt_one.trans_le firstConstant_one
  have hC := four_pos
  have hm := secondCost_nonneg m
  have hp : 0 ≤ embed := ENNReal.toReal_nonneg
  have h₁ := (A.estimate u).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left H.cost hc.le) hu' (norm_nonneg _) (by positivity))
  have h₂ := (B.estimate v).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ((test_second φ).cost.trans
      (mul_le_mul_of_nonneg_left (test_cost φ) (by positivity))) hc.le) hv'
      (norm_nonneg _) (by positivity))
  refine (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold derivativeCost
  ring

theorem test (φ : Core) :
    ∃ v : Horizontal (3/2), Represents (fun y => m y * φ y) v ∧
      ‖v‖ ≤ secondConstant * secondCost m * ‖testMap (3/2) φ‖ := by
  choose v hv he using H.derivative φ
  have h : MemLp (m * ⇑φ) 2 volume := (core_mem φ).mul H.bounded
  have hc : ContDiff ℝ 1 (m * ⇑φ) := (H.regular.mul φ.contDiff).of_le (by simp)
  obtain ⟨u,hu,hu'⟩ := recover hc h hv
  have hh : lpNorm (⇑φ) 2 volume ≤ ‖testMap (3/2) φ‖ := by
    have hh := Hs.physical_norm_le (by norm_num : (0:ℝ) ≤ 3/2) (testMap (3/2) φ)
    rwa [Lp.norm_def,eLpNorm_congr_ae (physical (by norm_num) (core_rep (3/2) φ)),
      toReal_eLpNorm (core_mem φ).1] at hh
  have hm : ‖h.toLp _‖ ≤ secondCost m * ‖testMap (3/2) φ‖ := by
    rw [Lp.norm_toLp,toReal_eLpNorm h.1]
    exact (product_lp H.bounded (core_mem φ)).trans
      (mul_le_mul (second_base m) hh lpNorm_nonneg (secondCost_nonneg _))
  have hs : ∑ i, ‖v i‖ ^ 2 ≤ 2 * (derivativeCost * secondCost m * ‖testMap (3/2) φ‖)^2 := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (he i) 2
  have hx := secondCost_nonneg m
  have hd := derivativeCost_nonneg
  have ht := zero_lt_one.trans_le secondConstant_one
  refine ⟨u,hu,le_of_sq_le_sq (hu'.trans ?_) (by positivity)⟩
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hm 2)
    (mul_le_mul_of_nonneg_left hs (by norm_num))).trans ?_
  unfold secondConstant
  linarith [mul_nonneg hd (sq_nonneg (secondCost m * ‖testMap (3/2) φ‖))]

theorem endpoint : Nonempty (Action m (3/2) (secondConstant * secondCost m)) :=
  extend H.bounded (by norm_num)
    (mul_nonneg (zero_le_one.trans secondConstant_one) (secondCost_nonneg m)) H.test

theorem action {b : ℝ} (hb : |b| ≤ 3/2) : Nonempty (Action m b (secondConstant * secondCost m)) :=
  H.endpoint.elim fun A => range H.bounded (by norm_num)
    ((second_base m).trans (le_mul_of_one_le_left (secondCost_nonneg m) secondConstant_one)) A hb

end Second

end Curvature.Initial.PlanarMultipliers
