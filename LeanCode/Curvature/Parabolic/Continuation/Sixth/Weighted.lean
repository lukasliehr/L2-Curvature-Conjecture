import Curvature.Parabolic.Continuation.Sobolev.Integer

/-!
# From single strings to the exact Fourier weight

For `sc:paracont:continuation`, apply the single-string bound to
the canonical word of each multi-index. Counting multiplicities in
the squared Fourier norm gives precisely 3^5 terms.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Sixth
open Graph (Plane)
open Sobolev (coordinateDirections directional axis MultiIndex Hs indices coefficient)

theorem weighted {f : Plane → ℝ} {u : H 5} {B : ℝ} (hB : 0 ≤ B)
    (hf : ContDiff ℝ ∞ f) (hu : Represents 5 f u)
    (hh : ∀ l : List (Fin 2), l.length ≤ 5 →
      (eLpNorm (directional (l.map axis) f) 2 volume).toReal ≤ B) :
    ‖u‖ ≤ (3:ℝ)^((5:ℝ)/2) * B := by
  have hp (α : MultiIndex 2) (hα : α ∈ indices 2 5) : ‖realIntegerPartial 5 u α‖ ≤ B := by
    let l := (List.finRange 2).flatMap fun j => List.replicate (α j) j
    have hl : l.map axis = coordinateDirections α := by
      simp only [l,List.map_flatMap,List.map_replicate,coordinateDirections,axis]
    have hn : l.length ≤ 5 := by
      rw [← List.length_map (f := axis),hl,Sobolev.coordinateDirections_length]
      exact Sobolev.mem_indices.mp hα
    rw [Lp.norm_def,eLpNorm_congr_ae (hu.partial_ae hf hα),spatialPartial,← hl]
    exact hh l hn
  apply le_of_sq_le_sq _ (by positivity)
  rw [Hs.real_integer_norm_sq (realIntegerPartial_weak 5 u)]
  refine (Finset.sum_le_sum (fun α hα => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hp α hα) 2) (Nat.cast_nonneg (coefficient 5 α)))).trans_eq ?_
  rw [← Finset.sum_mul,Sobolev.coefficient_sum,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

end Curvature.Parabolic.Continuation.Sixth
