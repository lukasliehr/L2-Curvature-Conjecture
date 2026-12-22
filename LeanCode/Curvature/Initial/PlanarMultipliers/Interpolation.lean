import Curvature.Initial.PlanarMultipliers.Extension
import Curvature.Initial.PlanarMultipliers.Dual
import Curvature.Initial.Horizontal.Plane
import Curvature.Heat.Scale.Operators

/-!
# Uniform interpolation between L² and an endpoint

For `st:fd062-2:multipliers`, use one bound at both endpoints
of the positive resolvent scale. This also covers zero cost.
The negative orders then use the same bound by transposition.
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

open Sharp.Fractional (mulOp mul_ae)
open Horizontal.Plane (positive injective lift realization)
open Heat.Scale (power)

variable {m : Field} {K d b t : ℝ} (hm : MemLp m ⊤ volume)

theorem realize (hd : 0 < d) (ht : t ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ b)
    (he : d*t = b) (y : L2) :
    power (positive hd) (t/2) y = Hs.physical hb (lift b y) := by
  subst b
  exact realization hd ht y

include hm in
theorem interpolate (hd : 0 < d) (hK : lpNorm m ⊤ volume ≤ K) (A : Action m d K)
    (hb : b ∈ Ioo (0:ℝ) d) : Nonempty (Action m b K) := by
  have hn := (norm_nonneg _).trans A.bound
  let T := (mulOp hm).toLinearMap
  have h₀ (u : L2) : ‖T u‖ ≤ K * ‖u‖ :=
    (base_bound hm u).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hr := realize hd (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) hd.le (mul_one d)
  have h₁ (y : L2) : ∃ z, power (positive hd) (1/2) z = T (power (positive hd) (1/2) y) ∧
      ‖z‖ ≤ K * ‖y‖ := by
    refine ⟨(lift d).symm (A.op (lift d y)),?_,?_⟩
    · rw [hr,hr,LinearIsometryEquiv.apply_symm_apply,A.physical_eq hm hd.le]
      rfl
    · rw [LinearIsometryEquiv.norm_map]
      simpa only [LinearIsometryEquiv.norm_map] using A.estimate (lift d y)
  let t := b/d
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨div_pos hb.1 hd,(div_lt_one hd).mpr hb.2⟩
  have ht' := realize hd (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩) hb.1.le
    (by unfold t; field_simp)
  apply extend hm hb.1.le hn
  intro φ
  let y := (lift b).symm (testMap b φ)
  obtain ⟨z,hz,he⟩ := Heat.Scale.operator (positive hd) (injective hd) ht T hn hn h₀ h₁ y
  have hy : lift b y = testMap b φ := LinearIsometryEquiv.apply_symm_apply ..
  rw [ht',ht',hy] at hz
  refine ⟨lift b z,represents hb.1.le ?_,?_⟩
  · rw [hz]
    filter_upwards [mul_ae hm (Hs.physical hb.1.le (testMap b φ)),
      physical hb.1.le (core_rep b φ)] with x he hf
    exact he.trans (congrArg (m x * ·) hf)
  · rw [LinearIsometryEquiv.norm_map]
    rwa [← Real.rpow_add_of_nonneg hn (sub_nonneg.mpr ht.2.le) ht.1.le,sub_add_cancel,
      Real.rpow_one,show ‖y‖ = ‖testMap b φ‖ from (lift b).symm.norm_map _] at he

include hm in
theorem range (hd : 0 < d) (hK : lpNorm m ⊤ volume ≤ K) (A : Action m d K)
    (hb : |b| ≤ d) : Nonempty (Action m b K) := by
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) : Nonempty (Action m s K) := by
    rcases hs.1.eq_or_lt with rfl|hs'
    · apply extend hm le_rfl ((norm_nonneg _).trans A.bound)
      intro φ
      let g := mulOp hm (Hs.physical le_rfl (testMap 0 φ))
      refine ⟨(Hs.zeroEquiv 2 ℂ).symm g,represents le_rfl ?_,?_⟩
      · rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply]
        filter_upwards [mul_ae hm (Hs.physical le_rfl (testMap 0 φ)),
          physical le_rfl (core_rep 0 φ)] with x he hf
        exact he.trans (congrArg (m x * ·) hf)
      · rw [LinearIsometryEquiv.norm_map]
        refine (base_bound hm _).trans (mul_le_mul hK (Hs.physical_norm_le _ _)
          (norm_nonneg _) ((norm_nonneg _).trans A.bound))
    rcases hs.2.eq_or_lt with rfl|hs''
    · exact ⟨A⟩
    exact interpolate hm hd hK A ⟨hs',hs''⟩
  obtain ⟨B⟩ := hp |b| ⟨abs_nonneg _,hb⟩
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h] at B
    exact ⟨B⟩
  rw [abs_of_nonpos h] at B
  simpa only [neg_neg] using B.negative hm (neg_nonneg.mpr h)

end Curvature.Initial.PlanarMultipliers
