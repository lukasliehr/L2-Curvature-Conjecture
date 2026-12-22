import Curvature.Initial.PlanarMultipliers.Energy
import Curvature.Initial.PlanarMultipliers.Interpolation

/-!
# Bounded C¹ coefficients with fourth-integrable gradient

First multiplier test of `st:fd062-2:multipliers`. The cost
contains the norm of the full Cartesian gradient tuple.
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

structure First (m : Field) : Prop where
  regular : ContDiff ℝ 1 m
  bounded : MemLp m ⊤ volume
  gradient : MemLp (classicalGradient m) 4 volume

def firstCost (m : Field) := lpNorm m ⊤ volume + lpNorm (classicalGradient m) 4 volume

def firstConstant := 2 + C (1/2)

theorem firstCost_nonneg (m : Field) : 0 ≤ firstCost m :=
  add_nonneg lpNorm_nonneg lpNorm_nonneg

theorem firstConstant_one : 1 ≤ firstConstant := by
  unfold firstConstant
  linarith [four_pos]

theorem first_base (m : Field) : lpNorm m ⊤ volume ≤ firstConstant * firstCost m :=
  (le_add_of_nonneg_right lpNorm_nonneg).trans
    (le_mul_of_one_le_left (firstCost_nonneg m) firstConstant_one)

namespace First

variable {m : Field} (H : First m)

include H

theorem test (φ : Core) :
    ∃ v : Horizontal 1, Represents (fun y => m y * φ y) v ∧
      ‖v‖ ≤ firstConstant * firstCost m * ‖testMap 1 φ‖ := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hc : ContDiff ℝ 1 (⇑φ) := φ.contDiff.of_le (by simp)
  have hg := Sobolev.classicalGradient_memLp hc φ.hasCompactSupport 2
  obtain ⟨u,hu,he⟩ := energy (H.regular.mul hc) (φ.hasCompactSupport.mul_left)
  change ‖u‖^2 = lpNorm (m * ⇑φ) 2 volume ^ 2 + lpNorm (classicalGradient (m * ⇑φ)) 2 volume ^ 2 at he
  have hl : lpNorm (⇑φ) 2 volume ≤ ‖testMap 1 φ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [test_energy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hD : lpNorm (classicalGradient (⇑φ)) 2 volume ≤ ‖testMap 1 φ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [test_energy]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hf := fourth (by norm_num : (1:ℝ)/2 ≤ 1) (core_rep 1 φ)
  have ht := (product_lp H.bounded (core_mem φ)).trans (mul_le_mul_of_nonneg_left hl lpNorm_nonneg)
  have h₁ := (product_lp H.bounded hg).trans (mul_le_mul_of_nonneg_left hD lpNorm_nonneg)
  have h₂ := (product_lp hf.1 H.gradient).trans (mul_le_mul_of_nonneg_right hf.2 lpNorm_nonneg)
  have hgrad : lpNorm (classicalGradient (m * ⇑φ)) 2 volume ≤
      lpNorm m ⊤ volume * ‖testMap 1 φ‖ +
      C (1/2) * ‖testMap 1 φ‖ * lpNorm (classicalGradient m) 4 volume := by
    rw [product_gradient H.regular hc]
    exact (lpNorm_add_le (hg.smul H.bounded) (by norm_num)).trans (add_le_add h₁ h₂)
  refine ⟨u,hu,?_⟩
  calc
    ‖u‖ ≤ lpNorm (m * ⇑φ) 2 volume + lpNorm (classicalGradient (m * ⇑φ)) 2 volume := by
      apply le_of_sq_le_sq _ (add_nonneg lpNorm_nonneg lpNorm_nonneg)
      rw [he,add_sq]
      have h := mul_nonneg (show 0 ≤ lpNorm (m * ⇑φ) 2 volume from lpNorm_nonneg)
        (show 0 ≤ lpNorm (classicalGradient (m * ⇑φ)) 2 volume from lpNorm_nonneg)
      linarith
    _ ≤ _ := by
      refine (add_le_add ht hgrad).trans ?_
      unfold firstConstant firstCost
      have ha := mul_nonneg (show 0 ≤ lpNorm m ⊤ volume from lpNorm_nonneg) (norm_nonneg (testMap 1 φ))
      have hb := mul_nonneg (show 0 ≤ lpNorm (classicalGradient m) 4 volume from lpNorm_nonneg)
        (norm_nonneg (testMap 1 φ))
      linarith [mul_nonneg four_pos.le ha]

theorem endpoint : Nonempty (Action m 1 (firstConstant * firstCost m)) :=
  extend H.bounded zero_le_one (lpNorm_nonneg.trans (first_base m)) H.test

theorem action {b : ℝ} (hb : |b| ≤ 1) : Nonempty (Action m b (firstConstant * firstCost m)) :=
  H.endpoint.elim fun A => range H.bounded zero_lt_one (first_base m) A hb

end First

end Curvature.Initial.PlanarMultipliers
