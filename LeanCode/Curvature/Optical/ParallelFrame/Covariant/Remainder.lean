import Curvature.Optical.ParallelFrame.Covariant.Transport

/-!
# Pointwise bounds after cancellation of the time derivative

The estimates for `st:fd096-1:frame-covariant` use the transported
pair itself as the orthonormal basis for the trace and the single
contraction. The coordinate direction contributes a factor √Λ.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (SlabField)
open Tensor (oneFormEquiv)
open Sobolev (axis)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "D" => ClosedData.cylinder 0 s X

theorem coeff_le (hz : z ∈ D) (k i : Fin 2) : |H.coeff z (axis k) i| ≤ √Λ := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (zero_le_one.trans H.one_le)]
  have he : H.γ z (H.frame z.1 z.2 i) (H.frame z.1 z.2 i) = 1 :=
    (H.frame_ortho hz i i).trans (if_pos rfl)
  have hc : H.coeff z (axis k) i ^ 2 ≤ H.γ z (axis k) (axis k) * 1 :=
    ((H.frame_orthogonal hz).cauchy (axis k) (H.frame z.1 z.2 i)).trans_eq
      (congrArg (_ * ·) he)
  rw [mul_one] at hc
  exact hc.trans (by simpa using (H.comparison _ hz (axis k)).2)

theorem K_axis (hz : z ∈ D) (k i : Fin 2) :
    |bilinear (H.K z) (axis k) (H.frame z.1 z.2 i)| ≤ √Λ * H.length H.K z := by
  have hk := H.length_nonneg H.K z
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (zero_le_one.trans H.one_le),mul_comm]
  have ho := H.evolution.orthogonal hz.1 z.2
  have hh := ParallelFrame.slot_sq ho (H.K z) (axis k) (H.frame z.1 z.2 i)
  have he : (H.P z.1).g z.2 (H.frame z.1 z.2 i) (H.frame z.1 z.2 i) = 1 :=
    (ho i i).trans (if_pos rfl)
  rw [he,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (ParallelFrame.axis_length ho k).2 (sq_nonneg _))

theorem twist_le (hz : z ∈ D) (ξ : SlabField 0 1) (k : Fin 2) :
    |H.twist ξ z (axis k)| ≤ 2 * √Λ * H.length ξ z := by
  have h (i j) : |H.coeff z (axis k) i * H.row ξ z j| ≤ √Λ * H.length ξ z := by
    rw [abs_mul]
    exact mul_le_mul (H.coeff_le hz k i) (H.frame_one_le hz ξ j) (abs_nonneg _) (Real.sqrt_nonneg _)
  exact (abs_sub _ _).trans ((add_le_add (h 0 1) (h 1 0)).trans_eq (by ring))

theorem trace_bound (hz : z ∈ D) :
    |H.geometry.tr H.geometry.K z| ≤ 2 * H.length H.K z := by
  rw [H.geometry.tr_eq hz (H.frame_orthogonal hz),Fin.sum_univ_two,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (H.frame_two_le hz H.K 0 0)
    (H.frame_two_le hz H.K 1 1))

theorem dot_bound (hz : z ∈ D) (i : Fin 2) :
    |H.row (H.geometry.dot H.geometry.K H.geometry.zeta) z i| ≤
      2 * H.length H.K z * H.length H.zeta z := by
  have hh (j : Fin 2) :
      |bilinear (H.K z) (H.frame z.1 z.2 i) (H.frame z.1 z.2 j) * H.row H.zeta z j| ≤
        H.length H.K z * H.length H.zeta z := by
    rw [abs_mul]
    exact mul_le_mul (H.frame_two_le hz _ _ _) (H.frame_one_le hz _ _)
      (abs_nonneg _) (H.length_nonneg _ _)
  rw [row,H.geometry.dot_eq hz (H.frame_orthogonal hz),Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (hh 0) (hh 1)).trans_eq (by ring))

theorem remainder_le (hz : z ∈ D) (i : Fin 2) :
    |H.remainder z i| ≤ 2 * H.length H.K z * (H.length H.zeta z + H.length H.kappaBar z) := by
  have he : H.remainder z i = H.row (H.geometry.dot H.geometry.K H.geometry.zeta) z i +
      H.geometry.tr H.geometry.K z * H.row H.kappaBar z i := by
    erw [remainder,row,H.geometry.torsionQ_apply,add_assoc,add_sub_cancel_left]
    rfl
  rw [he,mul_add]
  refine (abs_add_le _ _).trans (add_le_add (H.dot_bound hz i) ?_)
  rw [abs_mul]
  exact mul_le_mul (H.trace_bound hz) (H.frame_one_le hz _ _) (abs_nonneg _)
    (mul_nonneg (by norm_num) (H.length_nonneg _ _))

theorem term_le (hz : z ∈ D) (k i j : Fin 2) :
    |H.term z (axis k) i j| ≤
      3 * √Λ * H.length H.K z * (H.length H.zeta z + H.length H.kappaBar z) := by
  unfold term
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hh := mul_le_mul (H.K_axis hz k i) (H.frame_one_le hz H.zeta j) (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (H.length_nonneg _ _))
  refine (add_le_add (mul_le_mul (H.coeff_le hz k i) (H.remainder_le hz j)
    (abs_nonneg _) (Real.sqrt_nonneg _)) hh).trans ?_
  linarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg Λ) (H.length_nonneg H.K z))
    (H.length_nonneg H.kappaBar z)]

theorem rate_bound (hz : z ∈ D) (k : Fin 2) :
    |H.term z (axis k) 0 1 - H.term z (axis k) 1 0| ≤
      6 * √Λ * H.length H.K z * (H.length H.zeta z + H.length H.kappaBar z) :=
  (abs_sub _ _).trans ((add_le_add (H.term_le hz k 0 1) (H.term_le hz k 1 0)).trans_eq (by ring))

end Curvature.Optical.BroadFace
