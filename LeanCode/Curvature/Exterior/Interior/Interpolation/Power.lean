import Curvature.Exterior.Interior.Basic
import Curvature.Parabolic.Continuation.GN.Calculus.Power

/-!
# A divergence estimate for weighted gradients

For `st:fd094-1:schauder-step` the integral identity only needs
one derivative of the test field. The derivative of the vector
power at zero also covers nonintegral exponents above two.
-/

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Interior.Interpolation

open Parabolic.Continuation.GN (power power_deriv power_bound power_origin norm_power)
open Sobolev (Gradient)

abbrev Array3 := Gradient 3 Space

variable {q : ℝ}

theorem diagonal_le (A : Array3) : |∑ i, A i i| ≤ 2*‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin 3 => (1:ℝ)) (fun i => A i i)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one] at h
  have hh : ∑ i, A i i ^ 2 ≤ ‖A‖^2 := by
    rw [Sobolev.gradient_norm_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (A i) i) 2
  rw [sq_abs,mul_pow]
  linarith only [h,hh,sq_nonneg ‖A‖]

theorem quadratic_le (v : Space) (A : Array3) :
    |∑ i, ⟪v,A i⟫ * v i| ≤ ‖v‖^2 * ‖A‖ := by
  have h : ∑ i, ⟪v,A i⟫^2 ≤ ‖v‖^2 * ‖A‖^2 := by
    rw [Sobolev.gradient_norm_sq A,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [← EuclideanSpace.real_norm_sq_eq v]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

theorem power_trace (hq : 0 < q) (v : Space) (A : Array3) :
    |∑ i, fderiv ℝ (power q) v (A i) i| ≤ (q+2) * ‖v‖ ^ q * ‖A‖ := by
  by_cases hv : v = 0
  · simp [hv,(power_origin hq).fderiv,Real.zero_rpow hq.ne']
  have ht : (∑ i, fderiv ℝ (power q) v (A i) i) =
      ‖v‖ ^ q * (∑ i, A i i) + q * ‖v‖ ^ (q-2) * (∑ i, ⟪v,A i⟫ * v i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [power_deriv hv,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  rw [ht]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖v‖^q),
    abs_of_nonneg (by positivity : 0 ≤ q * ‖v‖ ^ (q-2))]
  have he : ‖v‖ ^ (q-2) * ‖v‖^2 = ‖v‖ ^ q := by
    rw [← Real.rpow_two,← Real.rpow_add (norm_pos_iff.mpr hv),sub_add_cancel]
  calc
    _ ≤ ‖v‖ ^ q * (2*‖A‖) + q * ‖v‖ ^ (q-2) * (‖v‖^2 * ‖A‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (diagonal_le _) (by positivity))
        (mul_le_mul_of_nonneg_left (quadratic_le ..) (by positivity))
    _ = ‖v‖ ^ q * (2*‖A‖) + q * (‖v‖ ^ (q-2) * ‖v‖^2) * ‖A‖ := by ring
    _ = _ := by rw [he]; ring

/-- Each row is the derivative of the weighted vector power in
one Cartesian direction. The cutoff derivative contributes twice. -/
theorem divergence_le (hq : 0 < q) (d v : Space) (A : Array3) :
    |∑ i, (d i • power q v + fderiv ℝ (power q) v (d i • v + A i)) i| ≤
      (q+2) * (‖d‖ * ‖v‖ + ‖A‖) * ‖v‖ ^ q := by
  let L := fderiv ℝ (power q) v
  have he : (∑ i, (d i • power q v + L (d i • v + A i)) i) =
      ⟪power q v + L v,d⟫ + ∑ i, L (A i) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have hl : ‖power q v + L v‖ ≤ (q+2) * ‖v‖^q * ‖v‖ := by
    refine (norm_add_le ..).trans ((add_le_add (norm_power q v).le
      (L.le_of_opNorm_le (power_bound hq _) v)).trans_eq ?_)
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  exact (add_le_add ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) (power_trace hq v A)).trans_eq (by ring)

end Curvature.Exterior.Interior.Interpolation
