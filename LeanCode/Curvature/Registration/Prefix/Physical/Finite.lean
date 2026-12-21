import Curvature.Registration.Prefix.Physical.Scaled

/-!
# Real finite sizes and extended time suprema

For `st:fd195-1:physical`, order monotonicity and the upper bound
on the scale give finite sums at every order through m. The
supremum is left in the extended nonnegative reals.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.PhysicalPrefix

variable {K v₀ T₀ η r : ℝ} {m i j p : ℕ} (P : PhysicalPrefix K v₀ T₀ η r m)

theorem H_nonneg (p : ℕ) (s : P.W.J) : 0 ≤ P.H p s := ENNReal.toReal_nonneg
theorem h_nonneg (p : ℕ) (s : P.W.J) : 0 ≤ P.h p s := ENNReal.toReal_nonneg
theorem Q_nonneg (p : ℕ) : 0 ≤ P.Q p := ENNReal.toReal_nonneg

theorem hₑ_mono (s : P.W.J) : Monotone (fun i => P.hₑ i s) :=
  Introduction.Background.partial_sums _

theorem Qₑ_mono : Monotone P.Qₑ := P.scaled_initial.spatial.intrinsicSize_mono _

include P in
theorem weight_le (j : ℕ) : ENNReal.ofReal (r ^ ((j:ℝ)+1/2)) ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.rpow_le_one P.scale_pos.le P.scale_le (by positivity))

theorem Qₑ_le (p : ℕ) : P.Qₑ p ≤ P.W.D.P p := by
  rw [P.Qₑ_eq]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_left (P.weight_le i) _).trans_eq (one_mul _)

theorem hₑ_le (p : ℕ) (s : P.W.J) : P.hₑ p s ≤ P.W.dev.H s p := by
  rw [P.hₑ_eq]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_left (P.weight_le i) _).trans_eq (one_mul _)

theorem hₑ_finite (hp : p ≤ m) (s : P.W.J) : P.hₑ p s < ⊤ :=
  (P.hₑ_le p s).trans_lt ((P.W.dev.space.H_mono s hp).trans_lt (P.finite s))

theorem Qₑ_finite (hp : p ≤ m) : P.Qₑ p < ⊤ :=
  (P.Qₑ_le p).trans_lt ((P.W.D.P_mono hp).trans_lt P.initial)

theorem ofReal_h (hp : p ≤ m) (s : P.W.J) : ENNReal.ofReal (P.h p s) = P.hₑ p s :=
  ENNReal.ofReal_toReal (P.hₑ_finite hp s).ne
theorem ofReal_Q (hp : p ≤ m) : ENNReal.ofReal (P.Q p) = P.Qₑ p :=
  ENNReal.ofReal_toReal (P.Qₑ_finite hp).ne
theorem ofReal_H (hp : p ≤ m) (s : P.W.J) : ENNReal.ofReal (P.H p s) = P.W.dev.H s p :=
  ENNReal.ofReal_toReal ((P.W.dev.space.H_mono s hp).trans_lt (P.finite s)).ne

theorem Q_mono (hi : i ≤ j) (hj : j ≤ m) : P.Q i ≤ P.Q j :=
  ENNReal.toReal_mono (P.Qₑ_finite hj).ne (P.Qₑ_mono hi)

theorem h_mono (hi : i ≤ j) (hj : j ≤ m) (s : P.W.J) : P.h i s ≤ P.h j s :=
  ENNReal.toReal_mono (P.hₑ_finite hj s).ne (P.hₑ_mono s hi)

theorem H_mono (hi : i ≤ j) (hj : j ≤ m) (s : P.W.J) : P.H i s ≤ P.H j s :=
  ENNReal.toReal_mono ((P.W.dev.space.H_mono s hj).trans_lt (P.finite s)).ne
    (P.W.dev.space.H_mono s hi)

theorem h_le (hp : p ≤ m) (s : P.W.J) : P.h p s ≤ P.H m s :=
  ENNReal.toReal_mono (P.finite s).ne ((P.hₑ_le p s).trans (P.W.dev.space.H_mono s hp))

theorem Q_le (hp : p ≤ m) : P.Q p ≤ (P.W.D.P m).toReal :=
  ENNReal.toReal_mono P.initial.ne ((P.Qₑ_le p).trans (P.W.D.P_mono hp))

theorem sup_eq (hp : p ≤ m) : P.sup p = ⨆ s, ENNReal.ofReal (P.h p s) := by
  simp_rw [P.ofReal_h hp]
  rfl

theorem h_eq (hp : p ≤ m) (s : P.W.J) :
    P.h p s = ∑ i ∈ Finset.range (p+1), r ^ ((i:ℝ)+1/2) *
      (P.W.dev.space.observerSize s i).toReal := by
  have ht := P.hₑ_finite hp s
  rw [P.hₑ_eq] at ht
  rw [h,P.hₑ_eq,ENNReal.toReal_sum (fun i hi => (ENNReal.sum_lt_top.mp ht i hi).ne)]
  simp_rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg P.scale_pos.le _)]

theorem Q_eq (hp : p ≤ m) :
    P.Q p = ∑ i ∈ Finset.range (p+1), r ^ ((i:ℝ)+1/2) *
      (P.W.D.metric.intrinsicTerm P.W.D.k_regular.coarea i).toReal := by
  have ht := P.Qₑ_finite hp
  rw [P.Qₑ_eq] at ht
  rw [Q,P.Qₑ_eq,ENNReal.toReal_sum (fun i hi => (ENNReal.sum_lt_top.mp ht i hi).ne)]
  simp_rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg P.scale_pos.le _)]

end Curvature.Registration.PhysicalPrefix
