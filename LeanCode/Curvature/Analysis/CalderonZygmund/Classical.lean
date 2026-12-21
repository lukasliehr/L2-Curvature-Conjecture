import Curvature.Analysis.CalderonZygmund.Gradient
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classical Newtonian derivatives

Lemma 11.15 (`st:fd011-1:classical`). Differentiate on coordinate
lines at a nonzero point. The identity for the trace is pointwise,
also at zero under the given kernel conventions.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

variable (i j : Fin 3) {x : X}

theorem N_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ N x :=
  contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_norm ℝ hx))
    (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hx))

theorem G_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ (G i) x :=
  (EuclideanSpace.proj i).contDiff.contDiffAt.div
    (contDiffAt_const.mul ((contDiffAt_norm ℝ hx).pow 3))
    (mul_ne_zero (by positivity) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))

theorem N_abs (x : X) : |N x| = (4*π)⁻¹ * ‖x‖⁻¹ := by
  rw [N,abs_div,abs_of_nonneg (by positivity : 0 ≤ 4*π*‖x‖),abs_neg,abs_one,one_div,mul_inv]

theorem G_abs (x : X) : |G i x| ≤ (4*π)⁻¹ * (‖x‖^2)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [G,abs_div,abs_of_nonneg (by positivity : 0 ≤ 4*π*‖x‖^3)]
  have he : |x i| ≤ ‖x‖ := (Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le x i)
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ 4*π*‖x‖^3)).trans_eq ?_
  have h := norm_ne_zero_iff.mpr hx
  field_simp

private theorem radius_line (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖x + t • axis i‖) (x i / ‖x‖) 0 := by
  have he : HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have hh := he.norm_sq.sqrt (by simp [hx])
  simpa only [Real.sqrt_sq (norm_nonneg _),zero_smul,add_zero,axis,
    EuclideanSpace.inner_single_right,conj_trivial,one_mul,mul_one,mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    using hh

theorem D_N (hx : x ≠ 0) : D i N x = G i x := by
  rw [D,← ((N_smooth hx).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  have h := (hasDerivAt_const (0:ℝ) (-1:ℝ)).div ((radius_line i hx).const_mul (4*π))
    (by simpa using mul_ne_zero (by positivity : 4*π ≠ 0) (norm_ne_zero_iff.mpr hx))
  refine h.deriv.trans ?_
  simp only [zero_smul,add_zero,zero_mul,neg_mul,one_mul,sub_neg_eq_add,zero_add,G]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp

theorem D_G (hx : x ≠ 0) : D j (G i) x = K i j x := by
  rw [D,← ((G_smooth i hx).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  have he : HasDerivAt (fun t : ℝ => (x + t • axis j) i) (if i = j then 1 else 0) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).mul_const (axis j i)).const_add (x i)
    simpa [axis,PiLp.single_apply,eq_comm] using hh
  have h := he.div (((radius_line j hx).pow 3).const_mul (4*π)) (by simp [hx,Real.pi_ne_zero])
  refine h.deriv.trans ?_
  norm_num only [Pi.pow_apply,zero_smul,add_zero,Nat.reduceSub,Nat.cast_ofNat,K]
  have hn := norm_ne_zero_iff.mpr hx
  field_simp

theorem D2_N (hx : x ≠ 0) : D j (D i N) x = K i j x := by
  have he : D i N =ᶠ[𝓝 x] G i := (eventually_ne_nhds hx).mono fun _ hy => D_N i hy
  rw [D,he.fderiv_eq]
  exact D_G i j hx

theorem K_trace (x : X) : ∑ i, K i i x = 0 := by
  simp only [K,if_true,one_mul,mul_assoc,← sq,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq,sub_self,zero_div]

end Curvature.Elliptic.CZ
