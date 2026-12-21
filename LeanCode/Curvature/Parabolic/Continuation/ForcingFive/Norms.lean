import Curvature.Parabolic.Continuation.ForcingFive.Definition
import Curvature.Parabolic.Continuation.ForcingFive.Factors
import Curvature.Parabolic.Continuation.SlopeProduct

/-!
# L² bounds by weight

For `st:strip:forcing-five`, a nonempty product of differentiated
slopes of weight m costs at most the order m+1 norm. At weight six
we need order seven, retaining a power of the small slope bound
whenever at least two factors are present.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Graph (Plane)
open Sobolev (classicalGradient Hs)
open Expansion (Term)
open Threshold (Gstar Gstar_one)

theorem sixth_nonneg (u : H 9) : 0 ≤ sixth u := norm_nonneg _
theorem seventh_nonneg (u : H 9) : 0 ≤ seventh u := norm_nonneg _

theorem order_mono {i j : ℝ} (hi : i ≤ 9) (hj : j ≤ 9) (hij : i ≤ j) (u : H 9) :
    ‖realLower hi 2 ℝ u‖ ≤ ‖realLower hj 2 ℝ u‖ := by
  simpa only [realLower_trans] using realLower_norm hij (realLower hj 2 ℝ u)

variable {r : Plane → ℝ} {u : H 9} {e : ℝ} {t : Term}
    (hr : ContDiff ℝ ∞ r) (hu : ∀ x, Hs.realRepresentative u x = r x)

include hr hu

theorem gradient_estimate : Estimate (fun x => ‖classicalGradient r x‖) (sixth u) := by
  obtain ⟨hm,hb⟩ := SlopeProduct.gradient hr hu
  refine ⟨hm.norm,?_⟩
  rw [← toReal_eLpNorm hm.norm.1,eLpNorm_norm]
  exact hb.trans (order_mono _ _ (by norm_num : (1:ℝ) ≤ 6) _)

variable (he : 0 ≤ e) (he' : e ≤ 1) (hp : ∀ x, ‖classicalGradient r x‖ ≤ e)
include he he' hp

theorem lengths_bound (hf : t.factors.length ≤ 6)
    (ht : 0 < t.weight) (hm : t.weight ≤ 6)
    {j : ℝ} (hj : j ≤ 9) (hj' : (t.weight:ℝ)+1 ≤ j) :
    Estimate (lengths t.factors r)
      (Gstar^6 * e^((orders t.factors).length-1) * ‖realLower hj 2 ℝ u‖) := by
  have heq := orders_weight t
  have hne : orders t.factors ≠ [] := by
    intro hz
    rw [hz,List.sum_nil] at heq
    exact ht.ne heq
  obtain ⟨hmem,hb⟩ := SlopeProduct.estimate hr hu hp he' _ hne (orders_pos _)
    (heq.trans_le hm)
  refine ⟨hmem,?_⟩
  rw [toReal_eLpNorm hmem.1] at hb
  have hG := zero_le_one.trans Gstar_one
  refine hb.trans (mul_le_mul ?_ (order_mono _ hj (by rwa [heq]) _) (norm_nonneg _) (by positivity))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ Gstar_one ((orders_length _).trans hf)) (by positivity)

theorem low_lengths (hf : t.factors.length ≤ 6) (ht : 0 < t.weight)
    (hm : t.weight ≤ 5) : Estimate (lengths t.factors r) (Gstar^6 * sixth u) := by
  have h := lengths_bound hr hu he he' hp hf ht (by omega)
    (show (6:ℝ) ≤ 9 by norm_num) (by exact_mod_cast (show t.weight+1 ≤ 6 by omega))
  refine h.mono (mul_le_mul_of_nonneg_right ?_ (sixth_nonneg _))
  exact mul_le_of_le_one_right (pow_nonneg (zero_le_one.trans Gstar_one) _)
    (pow_le_one₀ he he')

theorem top_lengths (hf : t.factors.length ≤ 6) (hm : t.weight = 6) :
    Estimate (lengths t.factors r)
      (Gstar^6 * e^((orders t.factors).length-1) * seventh u) :=
  lengths_bound hr hu he he' hp hf (by omega) hm.le (by norm_num) (by rw [hm]; norm_num)

end Curvature.Parabolic.Continuation.ForcingFive
