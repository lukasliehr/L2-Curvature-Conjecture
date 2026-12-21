import Curvature.Registration.Prefix.Physical.Finite

/-!
# Small zeroth-order budgets on the physical prefix

Definition 130.5 (`st:fd195-1:physical`). The original metric
and second form on the labels agree with the pullbacks at zero.
Apply the physical low estimate before scaling. The radius test
uses 1 + 11K and is valid also when the low size vanishes.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.PhysicalPrefix

variable {K v₀ T₀ η r : ℝ} {m : ℕ} (P : PhysicalPrefix K v₀ T₀ η r m)

theorem initial_size (i : ℕ) : P.W.D.P i = (P.W.dev.datum P.start).P i :=
  IsometricPullback.initial_size P.W.D (P.W.dev.datum P.start) P.W.dev.initialMap
    P.W.dev.initial_pullback.1 P.W.dev.initial_pullback.2 i

theorem initial_bound : P.W.D.P 0 ≤ ENNReal.ofReal (11*K) := by
  have H := P.W.window.controlled.intrinsic P.start (P.mem _)
  rw [P.initial_size,P.W.dev.datum_P_zero_volume]
  rw [P.W.dev.lowOrder_eq] at H
  refine le_trans ?_ H
  rw [add_comm]
  exact add_le_add le_self_add le_rfl

theorem h_zero_le (s : P.W.J) : P.h 0 s ≤ √r * K := by
  have he := (P.h_eq (Nat.zero_le m) s)
  rw [he,Finset.sum_range_one,Nat.cast_zero,zero_add,← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal P.nonnegative
    (P.W.window.curvature.bound s (P.mem _)).1) (Real.sqrt_nonneg _)

theorem Q_zero_le : P.Q 0 ≤ √r * (11*K) := by
  have hk := P.nonnegative
  have he := P.Q_eq (Nat.zero_le m)
  have h₀ : P.W.D.metric.intrinsicTerm P.W.D.k_regular.coarea 0 = P.W.D.P 0 := by
    rw [MaximalData.P,IsRiemannian.intrinsicSize,Finset.sum_range_one]
  rw [he,Finset.sum_range_one,Nat.cast_zero,zero_add,← Real.sqrt_eq_rpow,h₀]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity)
    P.initial_bound) (Real.sqrt_nonneg _)

include P in
theorem radius_test : √r * (11*K) ≤ η := by
  have hk := P.nonnegative
  have hη := P.eta_pos
  have h : √r ≤ η/(1+11*K) := Real.sqrt_le_iff.mpr ⟨by positivity,(le_min_iff.mp P.small).2⟩
  rw [le_div_iff₀ (by positivity)] at h
  linarith [Real.sqrt_nonneg r]

theorem Q_zero : P.Q 0 ≤ η := P.Q_zero_le.trans P.radius_test

theorem h_zero (s : P.W.J) : P.h 0 s ≤ η :=
  (P.h_zero_le s).trans ((mul_le_mul_of_nonneg_left
    (show K ≤ 11*K by linarith [P.nonnegative]) (Real.sqrt_nonneg r)).trans P.radius_test)

theorem sup_zero : P.sup 0 ≤ ENNReal.ofReal η := by
  rw [P.sup_eq (Nat.zero_le m)]
  exact iSup_le fun s => ENNReal.ofReal_le_ofReal (P.h_zero s)

end Curvature.Registration.PhysicalPrefix
