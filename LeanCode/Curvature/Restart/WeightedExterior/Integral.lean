import Curvature.Restart.WeightedExterior.Gain

/-!
# Weighted L² estimate including the zero Hessian

The compact support assumption is used in the integrations by
parts. The final right side contains only the unweighted lapse
gradient and the previously estimated weighted quadratic term.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


theorem square_real {Ω : Region} {f : X → ℝ} (hf : MemLp f 2 (vol Ω)) :
    (lp Ω f 2).toReal ^ 2 = ∫ x, f x ^ 2 ∂vol Ω := by
  rw [lp,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness), ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x := ∫ x, f x ^ 2 ∂vol Ω) (n := 2) (by positivity) (by decide)

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h


theorem v_mem : MemLp (v n) 2 (vol (exterior R)) :=
  ⟨h.continuous_v.aestronglyMeasurable (exterior R).isOpen.measurableSet,
    h.v_two.trans_lt ENNReal.ofReal_lt_top⟩

variable (hm : Multiplier R M m)
include hm

theorem source_mem : MemLp (source g k m n) 2 (vol (exterior R)) := by
  have hh := hm.product_mem (h.continuous_u.mul (h.continuous_u.add h.continuous_v)) 2
  exact (h.v_mem.add hh).ae_eq (.of_forall fun x => by
    change v n x + m x * (u g k x * (u g k x + v n x)) = _
    rw [source,mul_assoc])

theorem target_mem : MemLp (target m n) 2 (vol (exterior R)) :=
  hm.product_mem (D_continuous h.n_smooth 2).norm 2

theorem gain_integral : (lp (exterior R) (target m n) 2).toReal ^ 2 ≤
    gain Λ M * (lp (exterior R) (source g k m n) 2).toReal ^ 2 := by
  have hi := h.integrated hm
  have hx := (h.target_mem hm).integrable_sq
  have hy := (h.source_mem hm).integrable_sq
  have ha := integral_mono_ae hx (hi.1.const_mul (Λ^2))
    ((ae_restrict_mem (exterior R).isOpen.measurableSet).mono fun _ hz =>
      h.elliptic_lower (m := m) hz)
  have hb := integral_mono_ae (hi.2.1.const_mul (2 * Λ^2))
    ((hy.const_mul (gain Λ M)).add hx)
    ((ae_restrict_mem (exterior R).isOpen.measurableSet).mono fun _ hz => h.Young_bound hm hz)
  rw [integral_const_mul,hi.2.2] at ha
  simp only [Pi.add_apply] at hb
  rw [integral_add (hy.const_mul (gain Λ M)) hx,integral_const_mul,integral_const_mul] at hb
  rw [square_real (h.target_mem hm),square_real (h.source_mem hm)]
  linarith

theorem gain_norm : lp (exterior R) (fun x => m x • D 2 n x) 2 ≤
    ENNReal.ofReal (Real.sqrt (gain Λ M)) * lp (exterior R) (source g k m n) 2 := by
  have he : lp (exterior R) (fun x => m x • D 2 n x) 2 = lp (exterior R) (target m n) 2 :=
    eLpNorm_congr_norm_ae (.of_forall fun x => by rw [norm_smul,target,norm_mul,norm_norm])
  rw [he,lp,lp,← ENNReal.toReal_le_toReal (h.target_mem hm).2.ne (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (h.source_mem hm).2.ne), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (gain_nonneg ..)]
  exact h.gain_integral hm

end Slice
end Curvature.Restart.Exterior
