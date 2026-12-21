import Curvature.Analysis.CalderonZygmund.Newton.Potential
import Curvature.Measure.RadialTail

/-!
# Square-integrable derivatives of the Newton potential

For Proposition 11.17 (`sc:cz:newton`), part (d), convolve the
first derivative kernel with the data and with each first derivative
of the data. The same inverse-square bound at infinity gives L²
in both cases. The potential itself need not belong to L².
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

variable (i j : Fin 3) {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)

theorem G_far {x y : X} (hx : 0 < ‖x‖) (hy : 2*‖y‖ ≤ ‖x‖) :
    ‖G i (x-y)‖ ≤ π⁻¹ * invSquare x := by
  have hd : ‖x‖ / 2 ≤ ‖x-y‖ := by linarith [norm_sub_norm_le x y]
  rw [Real.norm_eq_abs]
  refine (G_abs i _).trans ((mul_le_mul_of_nonneg_left
    (inv_anti₀ (sq_pos_of_pos (half_pos hx)) (pow_le_pow_left₀
      (half_pos hx).le hd 2)) (by positivity : 0 ≤ (4*π)⁻¹)).trans_eq ?_)
  rw [invSquare]
  field_simp
  norm_num

include hf hk

theorem gradient_decay {x : X} (hx : 0 < ‖x‖)
    (hy : ∀ y ∈ tsupport f, 2*‖y‖ ≤ ‖x‖) :
    ‖D i (potential f) x‖ ≤ (π⁻¹ * (∫ y, ‖f y‖)) * invSquare x := by
  obtain ⟨hi,he⟩ := potential_gradient hf hk i x
  rw [he,convolve_swap,mul_right_comm,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm
    ((hf.continuous.integrable_of_hasCompactSupport hk).norm.const_mul _) ?_)
  intro y
  by_cases hm : y ∈ tsupport f
  · dsimp only
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (G_far i hx (hy _ hm)) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hm]

theorem gradient_mem : MemLp (D i (potential f)) 2 volume := by
  have hc := (D_smooth i (potential_smooth hf hk)).continuous
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  obtain ⟨R,hR,hr⟩ := hk.isCompact.isBounded.exists_pos_norm_lt
  let A := {x : X | 2*R ≤ ‖x-0‖}
  let c := π⁻¹ * (∫ y, ‖f y‖)
  have he : univ = closedBall (0:X) (2*R) ∪ A := by
    ext x
    exact ⟨fun _ => (le_total ‖x-0‖ (2*R)).imp_left mem_closedBall_iff_norm.mpr,
      fun _ => trivial⟩
  rw [← integrableOn_univ,he,integrableOn_union]
  refine ⟨(hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _),?_⟩
  have hi := (radial_tail (Or.inr rfl) (0:X) (show 0 < 2*R by positivity)).2.1
  refine Integrable.mono' (hi.const_mul (c^2)) (hc.norm.pow 2).aestronglyMeasurable ?_
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  filter_upwards [ae_restrict_mem hA] with x hx
  have ht : 2*R ≤ ‖x‖ := by simpa [A] using hx
  have hpos : 0 < ‖x‖ := by linarith
  have hb := gradient_decay i hf hk hpos (fun y hy => by linarith [hr _ hy])
  rw [Real.norm_of_nonneg (sq_nonneg _),sub_zero,show -(↑(3:ℕ):ℝ)-1 = -↑(4:ℕ) by norm_num,
    Real.rpow_neg hpos.le,Real.rpow_natCast]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
  rw [mul_pow,invSquare,inv_pow,← pow_mul]

theorem potential_hessian_mem : MemLp (D i (D j (potential f))) 2 volume := by
  have he : D i (D j (potential f)) = D j (potential (D i f)) := by
    funext x
    have hh := (Sobolev.test_convolution (ContinuousLinearMap.lsmul ℝ (E := ℂ) ℝ)
      (G_local j) hf hk).2.2 [axis i] x
    rw [show D j (potential f) = convolve (G j) f from funext fun y =>
      (potential_gradient hf hk j y).2,
      (potential_gradient (D_smooth i hf) (D_support i hk) j x).2]
    exact hh.2
  rw [he]
  exact gradient_mem j (D_smooth i hf) (D_support i hk)

end Curvature.Elliptic.CZ
