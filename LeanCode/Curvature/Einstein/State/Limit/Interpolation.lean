import Curvature.Einstein.State.Limit.Bounds
import Curvature.Sobolev.PhysicalInterpolation

/-!
# Interpolation across three orders of a state curve

For `st:fd029-3:iteration-limit`, interpolate in the Fourier norm on
a single slice and then use the multi-index comparison at both input
orders. The cost at order zero is one.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration.Curve

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I : Set ℝ} {k : ℕ∞} {u v : Field V} {t : ℝ} (hu : Curve I k u)

theorem interpolate_atOrder (m : ℕ) (ht : t ∈ I) :
    ‖hu.atOrder m t‖ ≤ ‖hu.atOrder 0 t‖ ^ (1 / ((m:ℝ)+1)) *
      ‖hu.atOrder (m+1) t‖ ^ ((m:ℝ) / (m+1)) := by
  let θ := (m:ℝ) / (m+1)
  have he : 1-θ = 1 / ((m:ℝ)+1) := by unfold θ; field_simp; ring
  have ht' : θ ≤ 1 := by unfold θ; rw [div_le_one (by positivity)]; linarith
  have hb : Sobolev.blend ↑(0:ℕ) ↑(m+1:ℕ) θ = (m:ℝ) := by
    unfold Sobolev.blend θ
    push_cast
    rw [mul_zero,zero_add,div_mul_cancel₀ _ (by positivity)]
  rw [← he]
  exact Sobolev.interpolation_base (Nat.cast_nonneg 0) (Nat.cast_nonneg (m+1))
    (Nat.cast_nonneg m) (Nat.cast_le.mpr (Nat.zero_le _)) (show 0 ≤ θ by unfold θ; positivity)
    ht' hb _ _ _ (hu.represents 0 ht) (hu.represents (m+1) ht) (hu.represents m ht)

theorem interpolate_sub (hv : Curve I k v) (m : ℕ) (ht : t ∈ I) :
    ‖hu.atOrder m t - hv.atOrder m t‖ ≤
      ‖hu.atOrder 0 t - hv.atOrder 0 t‖ ^ (1 / ((m:ℝ)+1)) *
      ‖hu.atOrder (m+1) t - hv.atOrder (m+1) t‖ ^ ((m:ℝ) / (m+1)) := by
  simpa only [hu.atOrder_sub hv _ ht] using (hu.sub hv).interpolate_atOrder m ht

include hu in
theorem pathSize_interpolation (hc : IsCompact I) (hi : I.Nonempty) (m : ℕ) :
    pathSize I m u ≤ 2^(m+1) * pathSize I 0 u ^ (1 / ((m:ℝ)+1)) *
      pathSize I (m+1) u ^ ((m:ℝ) / (m+1)) := by
  apply pathSize_le hi
  intro t ht
  let θ := (m:ℝ) / (m+1)
  let a := 1 / ((m:ℝ)+1)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθ' : θ ≤ 1 := by unfold θ; rw [div_le_one (by positivity)]; linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hlo : ‖hu.atOrder 0 t‖ ≤ pathSize I 0 u := by
    refine le_trans ?_ (hu.size_le_pathSize hc _ ht)
    simpa using (hu.size_comparison 0 ht).2
  have hhi : ‖hu.atOrder (m+1) t‖ ≤ 2^(m+1) * pathSize I (m+1) u :=
    (hu.size_comparison _ ht).2.trans
      (mul_le_mul_of_nonneg_left (hu.size_le_pathSize hc _ ht) (by positivity))
  have h₀ := pathSize_nonneg hi 0 u
  have h₁ := pathSize_nonneg hi (m+1) u
  refine (hu.size_comparison m ht).1.trans ((hu.interpolate_atOrder m ht).trans ?_)
  refine (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hlo ha)
    (Real.rpow_le_rpow (norm_nonneg _) hhi hθ) (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg h₀ _)).trans ?_
  rw [Real.mul_rpow (by positivity) h₁,← mul_assoc,mul_comm (pathSize I 0 u ^ a)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) hθ')
      (Real.rpow_nonneg h₀ _)) (Real.rpow_nonneg h₁ _)

end Curvature.Einstein.Iteration.Curve
