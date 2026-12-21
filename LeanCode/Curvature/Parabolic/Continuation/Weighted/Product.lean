import Curvature.Parabolic.Continuation.Weighted.Jets
import Curvature.Parabolic.Continuation.Norms
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Weighted spatial derivatives of the mixed jets

For `sc:paracont:weighted`, every derivative of the positive
power costs at most that power. Reserve two additional powers
of decay on each mixed jet. The resulting majorant belongs to
L² of the whole plane.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Weighted

open Graph (Plane)
open Weight (power bracket)
open Pointwise (Point strip)
open Sobolev (axis MultiIndex)
open Mixed (derivs subindices binomial)

theorem weight_partial (q : ℝ) (ν : MultiIndex 2) :
    ∃ B, 0 ≤ B ∧ ∀ x, |derivs axis ν (power q) x| ≤ B * power q x := by
  obtain ⟨B,hB,h⟩ := Weight.derivatives q ν
  refine ⟨B,hB,fun x => ?_⟩
  rw [Mixed.derivs_axis]
  exact (h x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Weight.one_le _) (sub_le_self _ (Nat.cast_nonneg _))) hB)

theorem product_cost {u v A B q : ℝ} {x : Plane}
    (hA : 0 ≤ A) (hu : |u| ≤ A * power q x) (hv : power (q+2) x * |v| ≤ B) :
    |u*v| ≤ A * B * power (-2) x := by
  have he : power q x = power (q+2) x * power (-2) x := by
    rw [power,power,power,← Real.rpow_add (Weight.pos _)]
    congr 1
    ring
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_
  rw [he,show A * (power (q+2) x * power (-2) x) * |v| =
      A * (power (q+2) x * |v|) * power (-2) x by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hA) (Weight.power_pos _ _).le

theorem majorant : MemLp (power (-2)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (Weight.smooth _).continuous.aestronglyMeasurable).mpr ?_
  have hi : Integrable (fun x : Plane => ((1:ℝ) + ‖x‖^2)^(-(4:ℝ)/2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine hi.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs,sq_abs,Weight.power_eq]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b q : ℝ} {P K : Set E} {r : Point E → ℝ} {n : ℕ}
    (hab : a < b) (ho : IsOpen P) (hs : ContDiffOn ℝ ∞ r (strip a b P))
    (hb : Decay.Bounded a b P r) (hr : Decay.Rapid a b P r)

def weightedSlice (q : ℝ) (G : Point E → ℝ) (p : E) (t : ℝ) (x : Plane) :=
  power q x * G (p,t,x)

include hab ho hs hb hr

theorem partial_bound (v : Fin n → Point E) (hk : IsCompact K) (hK : K ⊆ P)
    (hq : 0 ≤ q) (ν : MultiIndex 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ t ∈ Icc a b, ∀ x,
      |spatialPartial ν (weightedSlice q (Decay.jet a b P r v) p t) x| ≤ C * power (-2) x := by
  choose A hA ha using weight_partial q
  choose B hB hb' using fun β => extra_rapid hab ho hs hb hr v β K hk hK (q+2) (by positivity)
  let c (β : MultiIndex 2) := (binomial ν β : ℝ) * (A β * B (ν-β))
  have hc (β) : 0 ≤ c β :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA _) (hB _))
  refine ⟨∑ β ∈ subindices ν, c β,Finset.sum_nonneg fun _ _ => hc _,fun p hp t ht x => ?_⟩
  have hj := slice_smooth hab ho hs v (hK hp) ht
  have he := Mixed.product_open (ContinuousLinearMap.mul ℝ ℝ) axis isOpen_univ
    (Weight.smooth q).contDiffOn hj.contDiffOn ν (mem_univ x)
  dsimp only [ContinuousLinearMap.mul_apply'] at he
  rw [spatialPartial_eq]
  change |derivs axis ν (fun y => power q y * slice a b P r v p t y) x| ≤ _
  rw [he,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  dsimp only [c]
  rw [nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (product_cost (hA β) (ha β x) (hb' (ν-β) (p,t,x) ⟨hp,ht,mem_univ _⟩)) (Nat.cast_nonneg _)

end Curvature.Parabolic.Continuation.Weighted
