import Curvature.Extension.Classical.Products.Plus

/-!
# Enhanced source norm of a pair

Combine the two coordinates of the source using the Hilbert product
in the fibres and the sum of L¹ and weighted L² for the functions.
This version of the triangle bound also applies to an infinite norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature.Extension.Classical

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F] in
private theorem pair_norm_le (x : E) (y : F) :
    ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]⟩

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F] in
private theorem pair_eLpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {u : X → E} {v : X → F}
    (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume) :
    eLpNorm (fun x => WithLp.toLp 2 (u x, v x)) p volume ≤
      eLpNorm u p volume + eLpNorm v p volume := by
  refine (eLpNorm_mono_real (g := (fun x => ‖u x‖) + (fun x => ‖v x‖))
    (fun x => pair_norm_le _ _)).trans ?_
  simpa only [eLpNorm_norm] using eLpNorm_add_le hu.norm hv.norm hp

theorem plus_pair (u : Z E) (v : Z F) :
    zPlusNorm (fun x => WithLp.toLp 2 (u.repr x, v.repr x)) ≤ plus u + plus v := by
  have hw : AEStronglyMeasurable (fun x => p x ^ (3 / 2 : ℝ)) volume :=
    (p_continuous.rpow_const (fun x => Or.inl (p_pos x).ne')).aestronglyMeasurable
  unfold plus zPlusNorm
  rw [add_add_add_comm]
  exact add_le_add (pair_eLpNorm_le le_rfl u.repr_measurable v.repr_measurable)
    (pair_eLpNorm_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (hw.smul u.repr_measurable) (hw.smul v.repr_measurable))

end Curvature.Extension.Classical
