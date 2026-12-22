import Curvature.FIO.Branch.Integral
import Curvature.FIO.Branch.Order

/-!
# Scalar phases and uniform regularization

Definition 26.2 and Lemma 26.3 (`st:fio-b:homogeneous-setting`,
`st:fio-b:regularization`). The fixed smooth data determine one
constant for both signs, all finite scales and the uncut branch.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch.Data

variable (d : Data) (σ : Sign) (N : Scale)

theorem M_exterior_ae (f : Initial.Bounds.D) :
    ∀ᵐ x ∂volume, x ∉ d.K → d.M σ N f x = (frequency.symm f.val) x := by
  filter_upwards [Initial.Bounds.flat f] with x hx hK
  rw [d.M_exterior σ N f hK,hx]
  exact (Initial.Bounds.inverse f (v := Initial.Inversion.flat) (x := x) (fun _ => rfl)).symm

theorem jet_bound (j k : ℕ) (hj : j ≤ 8) (hk : k ≤ 2) (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ k (jets j (d.V σ N) x) ξ‖ ≤ d.constant * ‖ξ‖ ^ (1 - (k:ℤ)) := by
  interval_cases k
  · simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero,zpow_one] using
      ((d.bounds σ).jet N j hj x).size ξ
  · simpa only [norm_iteratedFDeriv_one,Nat.cast_one,sub_self,zpow_zero,mul_one] using
      d.spatial_first σ N j hj x hξ
  · rw [show (1:ℤ) - ↑(2:ℕ) = -1 by norm_num,zpow_neg_one,← div_eq_mul_inv]
    exact d.spatial_second σ N j hj x hξ

theorem regularization (j k : ℕ) (hj : j ≤ 8) (hk : k ≤ 2) (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ k (d.V σ N y) ξ) x‖ ≤
      d.constant * ‖ξ‖ ^ (1 - (k:ℤ)) :=
  (commute_orders j k (f := d.V σ N) (d.smooth_V σ N) x hξ).trans_le
    (d.jet_bound σ N j k hj hk x hξ)

end Curvature.FIO.Branch.Data
