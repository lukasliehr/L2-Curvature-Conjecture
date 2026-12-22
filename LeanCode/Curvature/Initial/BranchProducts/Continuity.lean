import Curvature.Initial.BranchProducts.Row

/-!
# Strong L² continuity on a closed prefix

Pointwise continuity in time of a uniformly bounded coefficient
gives strong continuity on each fixed L² vector. A varying vector
then uses only the same uniform bound. The parameter space can
be the closed interval itself, including its two endpoints.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.BranchProducts
open Parabolic.Graph (Plane)
open Sobolev (Hs L2Class axis classicalGradient Gradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open PlanarMultipliers (Field Core Second secondCost)
open Horizontal.FourierDerivative (part derivative)
open ForcedStrip.Measurable (testMap dense)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sharp.Fractional (mulOp mul_ae)
open PlanarMultipliers (L2 base_bound)

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {m : T → Field} (hm : ∀ t, MemLp (m t) ⊤ volume)
    {A : ℝ} (hb : ∀ t, lpNorm (m t) ⊤ volume ≤ A)
    (ht : ∀ y, Continuous (fun t => m t y))

include hb ht

theorem fixed (u : L2) : Continuous (fun t => mulOp (hm t) u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let F (s : T) (y : Plane) := ‖m s y * u y - m t y * u y‖^2
  have he (s : T) : ‖mulOp (hm s) u - mulOp (hm t) u‖^2 = ∫ y, F s y := by
    rw [Sobolev.l2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulOp (hm s) u) (mulOp (hm t) u),
      mul_ae (hm s) u,mul_ae (hm t) u] with y hy hs h
    rw [hy,Pi.sub_apply,hs,h]
  have hc : Tendsto (fun s => ∫ y, F s y) (𝓝 t) (𝓝 (∫ _ : Plane, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 4*A^2 * ‖u y‖^2)
      (.of_forall fun s => ?_) (.of_forall fun s => ?_)
      ((Sobolev.l2_sq_integrable u).const_mul _) (.of_forall fun y => ?_)
    · exact (((hm s).1.mul (Lp.memLp u).1).sub ((hm t).1.mul (Lp.memLp u).1)).norm.pow _
    · filter_upwards [ae_le_lpNorm_exponent_top (hm s),ae_le_lpNorm_exponent_top (hm t)]
        with y hs h
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans ?_
      rw [norm_mul,norm_mul]
      have h₁ := mul_le_mul_of_nonneg_right (hs.trans (hb s)) (norm_nonneg (u y))
      have h₂ := mul_le_mul_of_nonneg_right (h.trans (hb t)) (norm_nonneg (u y))
      exact (pow_le_pow_left₀ (by positivity) (add_le_add h₁ h₂) 2).trans_eq (by ring)
    · simpa only [F,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        (((((ht y).continuousAt (x := t)).tendsto.mul_const (u y)).sub_const (m t y * u y)).norm.pow 2)
  rw [integral_zero] at hc
  simp_rw [← he] at hc
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hc.sqrt)

theorem product {f : T → L2} (hf : Continuous f) :
    Continuous (fun t => mulOp (hm t) (f t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp (hf.continuousAt (x := t)).tendsto).const_mul A
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
    ((fixed hm hb ht (f t)).continuousAt (x := t)).tendsto
  refine squeeze_zero (fun s => norm_nonneg _) ?_ (by simpa only [mul_zero,zero_add] using h₁.add h₂)
  intro s
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mulOp (hm s) (f t)) _).trans ?_
  rw [← map_sub]
  exact add_le_add ((base_bound _ _).trans (mul_le_mul_of_nonneg_right (hb s) (norm_nonneg _))) le_rfl

end Curvature.Initial.BranchProducts
