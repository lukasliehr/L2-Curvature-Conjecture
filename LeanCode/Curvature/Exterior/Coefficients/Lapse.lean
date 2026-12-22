import Curvature.Exterior.Coefficients.Scales
import Curvature.Exterior.GraphLapse.Equation.Slice

/-!
# A common dyadic cutoff and lapse bound on comparison graphs

For `st:a16-exterior:coefficients`, the short-column condition is
uniform over the original fields. The physical lapse estimate then
holds at the point selected by the graph inverse on every slice.
-/

open Set

namespace Curvature.Exterior.Coefficients

open Einstein (SpatialVector)
open Interior (O)

variable {p : Parameters} {η τ M H L : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : Trajectory.Field}

theorem radius_mono : Monotone radius :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

/-- Increase the comparison cutoff before choosing the fields or the
physical time interval. -/
theorem choose_start (hM : 1 ≤ M) (jIn : ℕ) :
    ∃ j₀, jIn ≤ j₀ ∧ 16*M / radius j₀ < 1/32 ∧
      ∀ f : Fields, f.S ≤ 1 → ∀ j ≥ j₀, M * width f j < 1/32 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (512*M) (by norm_num : (1:ℝ) < 2)
  let j₀ := max jIn k
  have hr : 512*M < radius j₀ := hk.trans_le (radius_mono (le_max_right _ _))
  have hm : 16*M / radius j₀ < 1/32 :=
    (div_lt_iff₀ (radius_pos j₀)).mpr (by linarith only [hr])
  refine ⟨j₀,le_max_left _ _,hm,fun f hS j hj => ?_⟩
  have hw : width f j ≤ 16 / radius j := by
    rw [width,lengthScale,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hS]) (radius_pos j).le
  refine (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hM)).trans_lt ?_
  rw [← mul_div_assoc,mul_comm M]
  exact (div_le_div_of_nonneg_left (by positivity) (radius_pos j₀) (radius_mono hj)).trans_lt hm

theorem fourfold (j₀ : ℕ) : j₀ ≤ j₀+2 ∧ radius (j₀+2) = 4*radius j₀ := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [radius,radius,pow_add,mul_comm]
  norm_num

theorem graph_lapse (h : Buffered d H Y) (hc : c ∈ buffer (radius j) 3)
    (hb : ∀ t ∈ Icc 0 f.S, ∀ x ∈ buffer (radius j) 1, 0 ≤ 1 - f.lapse t x ∧
      1 - f.lapse t x ≤ L * (η^2 / radius j)) :
    ∀ t ∈ Icc 0 (width f j), ∀ z ∈ O (1/4),
      |d.graphLapse Y t z - 1| ≤ L * (η^2 / radius j) := by
  intro t ht
  have he : EqOn (d.graphLapse Y t)
      (f.lapse (lengthScale (radius j)*t) ∘ GraphLapse.physicalPoint j c Y t) (O (1/4)) :=
    fun _ _ => congrFun GraphLapse.lapse_value _
  intro z hz
  obtain ⟨hl,hu⟩ := hb _ (GraphLapse.physical_time ht)
    (GraphLapse.physicalPoint j c Y t z) (graph_buffer h hc ht hz)
  rw [he hz,Function.comp_apply,abs_sub_comm,abs_of_nonneg hl]
  exact hu

end Curvature.Exterior.Coefficients
