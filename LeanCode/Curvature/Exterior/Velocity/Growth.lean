import Curvature.Exterior.Velocity.Christoffel
import Curvature.Exterior.Velocity.Equation
import Curvature.Exterior.Velocity.Increment
import Curvature.Exterior.Velocity.Length

/-!
# Velocity growth along a normal column

For `st:fd094-1:velocity` the integral of the acceleration costs
Kη on the full interval. Integrate the Christoffel contribution on
the actual segment to retain its time factor.
-/

open Filter MeasureTheory Metric Set
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector point metric)
open Sobolev (axis)

namespace Velocity

def growth (K M M₁ : ℝ) := max (factor M * K) (6 * M₁ * M^2)

theorem growth_pos {K : ℝ} (hK : 1 ≤ K) (M M₁ : ℝ) : 0 < growth K M M₁ :=
  (mul_pos (factor_pos M) (zero_lt_one.trans_le hK)).trans_le (le_max_left _ _)

end Velocity

namespace Comparison

open Velocity (growth factor factor_pos)

variable {p : Parameters} {η τ M t : ℝ} {f : Fields} {j : ℕ} {c y : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {z : X}

theorem acceleration_le (hz : z ∈ source f j) (hs : C 0 * f.amplitude j ≤ 1/400) :
    ‖fderivWithin ℝ d.F (source f j) z (f.scaledAcceleration (radius j) c z)‖ ≤
      factor M * f.scaledLength (radius j) c z := by
  rw [← d.push_acceleration hz]
  exact (d.observer_comparison hz ((d.metric_bound (d.map.maps hz)).trans
    (hs.trans (by norm_num))) _).1

theorem velocity_derivative_le (hz : z ∈ source f j) (hs : C 0 * f.amplitude j ≤ 1/400) :
    let n := (f.scaled (radius j) c).n z
    ‖n • fderivWithin ℝ d.F (source f j) z (f.scaledAcceleration (radius j) c z) -
      n • Chart.christoffel (metric d.G) (d.F z) (d.V z) (d.V z)‖ ≤
      factor M * (n * f.scaledLength (radius j) c z) + 6 * C 1 * M^2 * f.amplitude j := by
  intro n
  have hΓ := d.christoffel_bound (d.map.maps hz) hs (d.V z) (d.V z)
  have hn : n ∈ Icc (1/2:ℝ) 1 := d.input.lapse _ (physical (c := c) hz)
  have hn' : 0 ≤ n := (by norm_num : (0:ℝ) ≤ 1/2).trans hn.1
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hn',mul_left_comm (factor M)]
  refine add_le_add (mul_le_mul_of_nonneg_left (d.acceleration_le hz hs) hn')
    ((mul_le_of_le_one_left (norm_nonneg _) hn.2).trans (hΓ.trans ?_))
  have he := d.input.amplitude_nonneg j
  have hC := d.costs 1
  rw [mul_assoc (6 * C 1 * f.amplitude j),← sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (d.bounded _ hz) 2)
    (by positivity : 0 ≤ 6 * C 1 * f.amplitude j)).trans_eq (by ring)

theorem velocity_growth (hs : C 0 * f.amplitude j ≤ 1/400)
    (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ ball (0:SpatialVector) (1/2)) :
    ‖d.V (point t y) - axis 0‖ ≤ growth p.K M (C 1) * (η + f.amplitude j * t) := by
  have h (r : ℝ) (hr : r ∈ Icc 0 (width f j)) : point r y ∈ source f j :=
    Einstein.BottomConstraints.mem_domain.mpr ⟨hr,hy⟩
  let A (r : ℝ) := (f.scaled (radius j) c).n (point r y) * f.scaledLength (radius j) c (point r y)
  obtain ⟨hc,hi⟩ := d.input.scaled_integral (radius_pos j) c y
  have hn (r : ℝ) (hr : r ∈ Icc 0 (width f j)) : 0 ≤ A r :=
    mul_nonneg (d.input.geometry.positive _ (physical (c := c) (h r hr))).le (Real.sqrt_nonneg _)
  have hd := Velocity.increment (B := 6 * C 1 * M^2 * f.amplitude j)
    ht (factor_pos M).le (d.continuous_V hy) hc hn (fun r hr =>
      ⟨_,d.hasDeriv_V hr hy,d.velocity_derivative_le (h r (Ioo_subset_Icc_self hr)) hs⟩)
  have he : d.V (point 0 y) = axis 0 := d.initial y hy
  rw [he] at hd
  refine hd.trans ?_
  rw [mul_add,mul_assoc (6 * C 1 * M^2)]
  exact add_le_add ((mul_le_mul_of_nonneg_left hi (factor_pos M).le).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) d.input.small.1))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (d.input.amplitude_nonneg _) ht.1))

end Comparison
end Curvature.Exterior
