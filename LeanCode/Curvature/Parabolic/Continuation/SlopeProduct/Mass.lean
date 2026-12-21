import Curvature.Parabolic.Composition.Jet.First
import Curvature.Parabolic.Continuation.SlopeProduct.Entries
import Curvature.Parabolic.Continuation.SlopeProduct.Symbol

/-!
# Exact squared norm for derivatives of the slope

For `st:strip:slope-product`, sum Plancherel over the full ordered
array. Passing to the inhomogeneous norm costs no constant.
-/

open Filter MeasureTheory Set
open scoped ContDiff Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.SlopeProduct
open Graph (Plane)
open Sobolev (Hs weight classicalGradient)
open Ordered (size Word)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {r : Plane → ℝ} {u : H 9} {j : ℕ}

theorem finite (hr : ContDiff ℝ ∞ r) (hu : ∀ x, rep u x = r x) (hj : j ≤ 6) :
    MemLp (size j (classicalGradient r)) 2 volume ∧
      ∃ B : ℝ, ∀ x, size j (classicalGradient r) x ≤ B := by
  have hd := entry_data hr hu hj
  constructor
  · have hc : Continuous (size j (classicalGradient r)) :=
      (Ordered.smooth (Ordered.gradient_smooth hr) j).continuous.norm
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    simp only [Real.norm_eq_abs,sq_abs,size_sq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => (hd a i).2.1
  · choose B hB using fun a i => (hd a i).1
    refine ⟨√(∑ a, ∑ i, B a i),fun x => Real.le_sqrt_of_sq_le ?_⟩
    rw [size_sq]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => hB a i x

theorem power_sum (hr : ContDiff ℝ ∞ r) (hu : ∀ x, rep u x = r x) (hj : j ≤ 6) :
    lpNorm (size j (classicalGradient r)) 2 volume ^ 2 =
      ∫ ξ, (4*π^2*‖ξ‖^2)^(j+1) * ‖u.val.frequency ξ‖^2 := by
  have hd := entry_data hr hu hj
  have hl : lpNorm (size j (classicalGradient r)) 2 volume =
      √(∫ x, size j (classicalGradient r) x ^ 2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (finite hr hu hj).1.1]
    simp [Real.sqrt_eq_rpow]
  rw [hl,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  have hs : (fun x => size j (classicalGradient r) x ^ 2) =
      fun x => ∑ a : Word j, ∑ i, spatialSq a i r x := funext (size_sq j r)
  have he : (fun ξ => (4*π^2*‖ξ‖^2)^(j+1) * ‖u.val.frequency ξ‖^2) =
      fun ξ => ∑ a : Word j, ∑ i, frequencySq a i u ξ := by
    funext ξ
    simp only [frequencySq,← Finset.sum_mul,symbol_sum]
  have hi (a : Word j) (i : Fin 2) (_ : i ∈ Finset.univ) := (hd a i).2.1
  have hi' (a : Word j) (i : Fin 2) (_ : i ∈ Finset.univ) := (hd a i).2.2.1
  rw [hs,he,integral_finsetSum _ (fun a _ => integrable_finsetSum _ (hi a)),
    integral_finsetSum _ (fun a _ => integrable_finsetSum _ (hi' a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (hi a),integral_finsetSum _ (hi' a)]
  exact Finset.sum_congr rfl fun i _ => (hd a i).2.2.2

theorem norm_le (hr : ContDiff ℝ ∞ r) (hu : ∀ x, rep u x = r x) (hj : j ≤ 6) :
    lpNorm (size j (classicalGradient r)) 2 volume ≤
      ‖realLower (show (j:ℝ)+1 ≤ 9 by norm_cast; omega) 2 ℝ u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  let v := realLower (show (j:ℝ)+1 ≤ 9 by norm_cast; omega) 2 ℝ u
  change _ ≤ ‖v.val‖^2
  rw [power_sum hr hu hj,Hs.norm_sq_eq_integral]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (Hs.integrable_weighted_sq v.val) ?_
  filter_upwards [realLower_frequency (show (j:ℝ)+1 ≤ 9 by norm_cast; omega) u] with ξ h
  change v.val.frequency ξ = _ at h
  rw [h,← Nat.cast_succ,Real.rpow_mul_natCast (Sobolev.weight_pos ξ).le,Real.rpow_two,
    Sobolev.weight_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_left zero_le_one) _) (sq_nonneg _)

theorem gradient (hr : ContDiff ℝ ∞ r) (hu : ∀ x, rep u x = r x) :
    MemLp (classicalGradient r) 2 volume ∧
      (eLpNorm (classicalGradient r) 2 volume).toReal ≤
        ‖realLower (by norm_num : (1:ℝ) ≤ 9) 2 ℝ u‖ := by
  have hm := (finite hr hu (Nat.zero_le 6)).1
  have hh := norm_le hr hu (Nat.zero_le 6)
  have he : size 0 (classicalGradient r) = fun x => ‖classicalGradient r x‖ :=
    funext (Ordered.size_zero _)
  rw [he] at hm
  rw [← toReal_eLpNorm (finite hr hu (Nat.zero_le 6)).1.1,he,eLpNorm_norm] at hh
  refine ⟨⟨(Ordered.gradient_smooth hr).continuous.aestronglyMeasurable,
    by simpa only [eLpNorm_norm] using hm.2⟩,?_⟩
  exact hh.trans_eq (realLower_norm_eq _ _ (by norm_num) u)

end Curvature.Parabolic.Continuation.SlopeProduct
