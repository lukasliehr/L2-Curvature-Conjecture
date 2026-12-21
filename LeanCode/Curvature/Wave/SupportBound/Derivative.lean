import Curvature.Wave.SupportBound.Constants
import Curvature.Wave.SupportBound.Inverse
import Curvature.Wave.SupportBound.Lower

/-!
# The time derivative one Sobolev order lower

For `st:a3-linear-wave:support-independent`, lower the original equation
before applying the inverse coefficient. All projections are contractions
at the corresponding orders. The inverse never passes through a projection.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Wave.SupportBound
open Sobolev
open Multipliers (mulH mulH_bound lower_mulH)

variable {d q s n : ℕ} {S : System d q} {T lam Λ t : ℝ} (h : S.Bounded T lam Λ)

private theorem partial_control (hn : n < s) (j : Fin d) (U : H d q ↑(s+1:ℕ)) :
    ‖lower (Nat.cast_le.mpr hn.le) (spatialPartial s j U)‖ ≤
      Multipliers.D d n * ‖lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U‖ := by
  rw [lower_spatialPartial hn.le]
  refine (Multipliers.partial_bound n j _).trans (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (Multipliers.one_le_D _ _)))
  exact (lower_lower (Nat.cast_le.mpr hn) (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U) ▸
    lower_bound (Nat.cast_le.mpr hn) (lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U)

private theorem term_control {A : Multipliers.Field d s q} {B : Multipliers.Field d n q}
    {M c : ℝ} (hn : n ≤ s) (he : smoothBounded.field A = smoothBounded.field B)
    (hb : ‖B‖ ≤ M) {v : H d q s} (hv : ‖lower (Nat.cast_le.mpr hn) v‖ ≤ c) :
    ‖lower (Nat.cast_le.mpr hn) (mulH s A v)‖ ≤ Multipliers.P d n * M * c := by
  rw [lower_mulH hn he]
  exact (mulH_bound B _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hb
    (Multipliers.P_nonneg _ _)) hv (norm_nonneg _)
      (mul_nonneg (Multipliers.P_nonneg _ _) ((norm_nonneg _).trans hb)))

theorem linear_bound (hn : n < s) (ht : t ∈ Icc 0 T) (U : H d q ↑(s+1:ℕ)) :
    ‖lower (Nat.cast_le.mpr hn.le)
      ((∑ j, mulH s (h.a j s t) (spatialPartial s j U)) +
        mulH s (h.b s t) (lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U))‖ ≤
      ((d:ℝ)+1) * Multipliers.P d n * S.M T s * Multipliers.D d n *
        ‖lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U‖ := by
  let V := lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U
  let c := Multipliers.P d n * S.M T s * (Multipliers.D d n * ‖V‖)
  have hA (j) : ‖lower (Nat.cast_le.mpr hn.le)
      (mulH s (h.a j s t) (spatialPartial s j U))‖ ≤ c :=
    term_control hn.le
      (((h.A_bounded j).field_zero h.time (h.A_smooth j) s ht).trans
        ((h.A_bounded j).field_zero h.time (h.A_smooth j) n ht).symm)
      (h.a_bound j hn.le ht) (partial_control hn j U)
  have hB : ‖lower (Nat.cast_le.mpr hn.le) (mulH s (h.b s t) V)‖ ≤ c :=
    term_control hn.le
      ((h.B_bounded.field_zero h.time h.B_smooth s ht).trans
        (h.B_bounded.field_zero h.time h.B_smooth n ht).symm)
      (h.b_bound hn.le ht) ((lower_bound _ V).trans
        (le_mul_of_one_le_left (norm_nonneg _) (Multipliers.one_le_D _ _)))
  rw [map_add,map_sum]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hA j))) hB).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold c V
  ring

theorem projected_bound (hn : n < s) (ht : t ∈ Icc 0 T) (P : Cutoff)
    (U : H d q ↑(s+1:ℕ)) :
    ‖lower (Nat.cast_le.mpr hn.le) (P.H s
      ((∑ j, mulH s (h.a j s t) (spatialPartial s j (P.H ↑(s+1:ℕ) U))) +
        mulH s (h.b s t) (lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) (P.H ↑(s+1:ℕ) U))))‖ ≤
      ((d:ℝ)+1) * Multipliers.P d n * S.M T s * Multipliers.D d n *
        ‖lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U‖ := by
  rw [P.lower_H]
  apply (P.H_norm _).trans
  refine (linear_bound h hn ht _).trans ?_
  rw [P.lower_H]
  have hp := Multipliers.P_nonneg d n
  have hm := h.M_nonneg s
  have hd := zero_le_one.trans (Multipliers.one_le_D d n)
  exact mul_le_mul_of_nonneg_left (P.H_norm _) (by positivity)

theorem time_derivative (hs : 1 ≤ s) (ht : t ∈ Icc 0 T) (P : Cutoff)
    {U : H d q ↑(s+1:ℕ)} {V F : H d q s}
    (heq : mulH s (h.a₀ s t) V + P.H s
      ((∑ j, mulH s (h.a j s t) (spatialPartial s j (P.H ↑(s+1:ℕ) U))) +
        mulH s (h.b s t) (lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) (P.H ↑(s+1:ℕ) U))) = F) :
    ‖lower (Nat.cast_le.mpr (Nat.sub_le s 1)) V‖ ≤ D d s lam (S.M T s) *
      (‖F‖ + ‖lower (by simp : (s:ℝ) ≤ ↑(s+1:ℕ)) U‖) := by
  have hn : s-1 < s := by omega
  have he := congrArg (lower (Nat.cast_le.mpr hn.le)) (eq_sub_of_add_eq heq)
  have h₀ : smoothBounded.field (h.a₀ s t) = smoothBounded.field (h.a₀ (s-1) t) :=
    (h.A₀_bounded.field_zero h.time h.A₀_smooth s ht).trans
      (h.A₀_bounded.field_zero h.time h.A₀_smooth (s-1) ht).symm
  rw [lower_mulH hn.le h₀,map_sub] at he
  apply derivative_bound h.positive (h.M_nonneg s) (norm_nonneg _) (norm_nonneg _)
  rw [← h.inv₀_cancel (s-1) ht (lower (Nat.cast_le.mpr hn.le) V),he]
  refine (mulH_bound _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (h.inv₀_bound hn.le ht) (Multipliers.P_nonneg _ _))
    ?_ (norm_nonneg _) (mul_nonneg (Multipliers.P_nonneg _ _) (Multipliers.Q_pos h.positive _ _).le))
  exact (norm_sub_le _ _).trans (add_le_add (lower_bound _ _) (projected_bound h hn ht P U))

end Curvature.Wave.SupportBound
