import Curvature.Parabolic.Continuation.Decay
import Curvature.Parabolic.Continuation.Barrier
import Curvature.Parabolic.Continuation.ForcingFive.Exterior
import Curvature.Parabolic.Continuation.Sobolev.Jets

/-!
# Incoming families and comparison in the flat region

For `sc:paracont:weighted` only the exterior radius is shared by
all data. No uniformity of the extensions past the terminal time
or of the ellipticity constants is required.
-/

open Filter Metric Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Weighted

open Pointwise (Point strip)
open Graph (Plane Field Label slope)
open Weight (power bracket)

structure Incoming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b R : ℝ) (P : Set E) (r : Point E → ℝ) : Prop where
  lt : a < b
  open_set : IsOpen P
  smooth : ContDiffOn ℝ ∞ r (strip a b P)
  bounded : Decay.Bounded a b P r
  zero : ∀ p ∈ P, ∀ y, r (p,a,y) = 0
  solution : ∀ p ∈ P, ∃ (g k : Field) (lo hi : ℝ), Data R lo hi g k ∧
    ∃ u : ClosedSolution g k a b, EqOn (fun z => r (p,z)) u.r (Graph.strip (Icc a b))

theorem outer_entry (p : Plane) (i j : Fin 2) : |outerMatrix p i j| ≤ 1 := by
  have hc (i : Fin 2) : |p i| ≤ ‖p‖ := PiLp.norm_apply_le p i
  have hd : 0 < 1 + ‖p‖^2 := by positivity
  have hh : |(1 + ‖p‖^2)⁻¹ * (p i * p j)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hd),abs_mul,inv_mul_le_iff₀ hd,mul_one]
    exact (mul_le_mul (hc i) (hc j) (abs_nonneg _) (norm_nonneg _)).trans
      (by rw [← sq]; exact le_add_of_nonneg_left zero_le_one)
  rw [outerMatrix,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Graph.Coefficient.square,Matrix.vecMulVec_apply]
  by_cases he : i = j
  · subst j
    rw [Matrix.one_apply_eq]
    have hp := mul_nonneg (inv_pos.mpr hd).le (mul_self_nonneg (p i))
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hh).2])
  · rw [Matrix.one_apply_ne he,zero_sub,abs_neg]
    exact hh

def amplitude (R N M : ℝ) := M * (1+R^2)^(N/2)

theorem amplitude_nonneg (R N : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ amplitude R N M := mul_nonneg hM (Real.rpow_nonneg (by positivity) _)

theorem disk_bound {R N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    {x : Plane} (hx : ‖x‖ ≤ R) :
    M ≤ amplitude R N M * power (-N) x := by
  rw [power,Real.rpow_neg (Weight.pos x).le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (Weight.pos x) N)]
  change M * power N x ≤ M * _
  rw [Weight.power_eq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) 1) (by positivity)) hM

variable {a b R lo hi M N : ℝ} {g k : Field}

def matrix (g : Field) (w : Label → ℝ) (x : Label) := A g x.1 x.2 (w x) (slope w x)

theorem barrier_data (hab : a < b) (h : Data R lo hi g k) (u : ClosedSolution g k a b)
    (hN : 0 ≤ N) (hM : 0 ≤ M) (h₀ : ∀ y, u.r (a,y) = 0)
    (hb : ∀ t ∈ Icc a b, ∀ y, |u.r (t,y)| ≤ M) :
    Barrier.Data a b 1 N (amplitude R N M) {y | R < ‖y‖} u.r
      (remainderRhs g k u.r) (matrix g u.r) where
  lt := hab
  open_Ω := isOpen_lt continuous_const continuous_norm
  hK := le_rfl
  hN := hN
  hM := amplitude_nonneg _ _ hM
  bounded := ⟨M,hb⟩
  continuous := by
    have hc := u.extension.regular.spatial.continuous.mono
      (Set.prod_mono u.inside (Subset.refl (univ : Set Plane)))
    change ContinuousOn u.extension.path.remainder _
    rw [← path_remainder u.extension.path]
    exact hc.sub continuous_fst.continuousOn
  spatial _ ht := (u.extension.path.slice_smooth (u.inside ht)).of_le
    (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  time _ ht y := (u.extension.remainder_derivative (u.inside ht) y).mono u.inside
  initial := h₀
  outside t ht y hy := (hb t ht y).trans (disk_bound hN hM (le_of_not_gt hy))
  posDef _ _ _ _ := positive_A h _ _ _ _
  entry t _ y hy i j := by
    rw [matrix,(exterior_horizontal h _ _ _ hy).1]
    exact outer_entry _ i j
  inequality t _ y hy := by
    simp only [remainderRhs,matrix,add_sub_cancel_left,one_mul]
    rw [(exterior_horizontal h _ _ _ hy).2]
    exact (ForcingFive.outerSource_le _).trans (le_add_of_nonneg_left (abs_nonneg _))

end Curvature.Parabolic.Continuation.Weighted
