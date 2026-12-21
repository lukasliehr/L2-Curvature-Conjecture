import Curvature.Restart.WeightedExterior.Sobolev

/-!
# Weighted first derivatives and the quadratic error

The same multiplier applies to the gradient of the metric and to
the second fundamental form. Interpolation of the unweighted
coefficient uses only its L² and pointwise bounds.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Extension.Ball.Density (D₁ D₂)
open Weighted.ExteriorCutoff (D₁_smooth hessian_at)
open Sobolev (S₃)
local instance : InnerProductSpace ℝ Mat := Harmonic.InteriorHessian.frobeniusInner 3

def lowCost (M : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal S₃ * (1 + ENNReal.ofReal M * ENNReal.ofReal M)

theorem lowCost_lt_top (M : ℝ) : lowCost M < ⊤ := by unfold lowCost; finiteness

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h


theorem continuous_u : ContinuousOn (u g k) (exterior R) :=
  (D_continuous h.g_smooth 1).norm.add h.k_smooth.continuousOn.norm

theorem continuous_v : ContinuousOn (v n) (exterior R) :=
  (D_continuous h.n_smooth 1).norm

theorem lp_two : lp (exterior R) (u g k + v n) 2 ≤ ENNReal.ofReal M :=
  le_self_add.trans h.size

theorem v_two : lp (exterior R) (v n) 2 ≤ ENNReal.ofReal M := by
  refine (eLpNorm_mono_real (fun x => ?_)).trans h.lp_two
  rw [Pi.add_apply,Real.norm_of_nonneg (show 0 ≤ v n x from norm_nonneg _)]
  exact le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem lp_three : lp (exterior R) (u g k + v n) 3 ≤ ENNReal.ofReal M := by
  have hh := pow_le_pow_left₀ zero_le h.lp_two 2
  rw [lp,Weighted.eLpNorm_two_sq] at hh
  rw [lp,← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 3),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat,one_div,ENNReal.rpow_inv_rpow (by norm_num),ENNReal.rpow_ofNat,
    pow_succ]
  refine le_trans ?_ (mul_le_mul_left hh _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
  rw [ENNReal.rpow_ofNat,pow_succ]
  refine mul_le_mul_right ?_ _
  rw [← ofReal_norm,Real.norm_of_nonneg (by simp only [Pi.add_apply,u,v]; positivity)]
  exact ENNReal.ofReal_le_ofReal (h.pointwise hx)

theorem six (hm : Multiplier R M m) :
    lp (exterior R) (fun x => m x * u g k x) 6 ≤ lowCost M * Z g k m R := by
  have hM := zero_le_one.trans h.one
  have hd := D₁_smooth h.g_smooth
  have hk := hm.six hM h.k_smooth
  have hg := hm.six hM hd
  have ht : lp (exterior R) (D₁ g) 2 ≤ ENNReal.ofReal M := by
    refine (eLpNorm_mono_real (fun x => ?_)).trans h.lp_two
    simp only [Pi.add_apply,u,v,D_one]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hk' : lp (exterior R) k 2 ≤ ENNReal.ofReal M := by
    refine (eLpNorm_mono_real (fun x => ?_)).trans h.lp_two
    simp only [Pi.add_apply,u,v]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have he : lp (exterior R) (m • D₁ (D₁ g)) 2 =
      lp (exterior R) (fun x => m x • D 2 g x) 2 := by
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
    have hc := h.g_smooth.contDiffAt ((exterior R).isOpen.mem_nhds hx)
    rw [Pi.smul_apply',norm_smul,norm_smul,Harmonic.Finish.classical_second g hc,
      ← hessian_at hc]
    rfl
  have he' : lp (exterior R) (m • D₁ k) 2 = lp (exterior R) (fun x => m x • D 1 k x) 2 :=
    eLpNorm_congr_norm_ae (.of_forall fun x => by rw [Pi.smul_apply',norm_smul,norm_smul,D_one])
  rw [he] at hg
  rw [he'] at hk
  let L := ENNReal.ofReal S₃ * (1 + ENNReal.ofReal M * ENNReal.ofReal M)
  have hc : ENNReal.ofReal M * ENNReal.ofReal M ≤
      ENNReal.ofReal M * ENNReal.ofReal M * Z g k m R :=
    le_mul_of_one_le_right zero_le (le_self_add.trans le_self_add)
  have hb : ∀ {A B}, A ≤ Z g k m R → B ≤ ENNReal.ofReal M →
      ENNReal.ofReal S₃ * (A + ENNReal.ofReal M * B) ≤ L * Z g k m R := by
    intro A B hA hB
    unfold L
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_right (add_le_add hA ((mul_le_mul_right hB _).trans hc)) _
  have hm₁ := (hm.product_mem hd.continuousOn 6).1.norm
  have hm₂ := (hm.product_mem h.k_smooth.continuousOn 6).1.norm
  have hs := eLpNorm_add_le hm₁ hm₂ (by norm_num : (1:ℝ≥0∞) ≤ 6)
  rw [eLpNorm_norm,eLpNorm_norm] at hs
  have heq : (fun x => m x * u g k x) =ᵐ[vol (exterior R)]
      (fun x => ‖(m • D₁ g) x‖) + (fun x => ‖(m • k) x‖) := by
    filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
    simp only [u,D_one,Pi.add_apply,Pi.smul_apply',norm_smul,Real.norm_of_nonneg (hm.nonneg x hx),
      mul_add]
  refine (eLpNorm_congr_ae heq).trans_le (hs.trans ((add_le_add
    (hg.trans (hb (le_add_self.trans le_self_add) ht)) (hk.trans (hb le_add_self hk'))).trans_eq ?_))
  unfold L lowCost
  ring

theorem quadratic (hm : Multiplier R M m) :
    lp (exterior R) (fun x => m x * u g k x * (u g k x + v n x)) 2 ≤
      (lowCost M * ENNReal.ofReal M) * Z g k m R := by
  letI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hu := (hm.product_mem h.continuous_u 6).1
  have hv : AEStronglyMeasurable (u g k + v n) (vol (exterior R)) :=
    (h.continuous_u.add h.continuous_v).aestronglyMeasurable (exterior R).isOpen.measurableSet
  exact (eLpNorm_smul_le_mul_eLpNorm hv hu).trans
    ((mul_le_mul' (h.six hm) h.lp_three).trans_eq (mul_right_comm _ _ _))

end Slice
end Curvature.Restart.Exterior
