import Curvature.Initial.ScalarFreeze.Geometry
import Curvature.Heat.Holder

/-!
# Jacobian error in the frozen pairing

The substitution is applied to the product of the continuous inverse
Fourier representatives. Keeping the same lower Jacobian in both
factors gives the constant 10 in `st:scalar-assembly:freeze`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}

theorem inverse_mem (f : D) : MemLp (inverse f) 2 volume :=
  (Lp.memLp (FIO.frequency.symm f.val)).ae_eq (inverse_spec f).2

theorem inverse_norm (f : D) : lpNorm (inverse f) 2 volume = ‖f.val‖ := by
  rw [← toReal_eLpNorm (inverse_mem f).1,← eLpNorm_congr_ae (inverse_spec f).2,
    ← Lp.norm_def,FIO.frequency.symm.norm_map]

theorem inverse_pair (v w : D) : pair (inverse v) (inverse w) = ⟪w.val,v.val⟫_ℂ := by
  rw [pair,← FIO.frequency.symm.inner_map_map w.val v.val,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(inverse_spec v).2,(inverse_spec w).2] with x hv hw
  rw [hv,hw]

private theorem pair_integrable {F G : Space → ℂ} (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) : Integrable (fun x => ⟪G x,F x⟫_ℂ) volume := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hG.toLp G) (hF.toLp F)).congr ?_
  filter_upwards [hG.coeFn_toLp,hF.coeFn_toLp] with x hg hf
  rw [hg,hf]

theorem scalar_pair_difference {F G U V : Space → ℂ} (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) :
    ‖pair F G - pair U V‖ ≤ lpNorm (F-U) 2 volume * lpNorm G 2 volume +
      lpNorm U 2 volume * lpNorm (G-V) 2 volume := by
  have hb (f g : FIO.Scalar) : ‖⟪g,f⟫_ℂ‖ ≤ ‖f‖ * ‖g‖ := by
    rw [mul_comm]
    exact norm_inner_le_norm _ _
  rw [pair_eq hF hG,pair_eq hU hV,← toReal_eLpNorm (hF.sub hU).1,
    ← toReal_eLpNorm hG.1,← toReal_eLpNorm hU.1,← toReal_eLpNorm (hG.sub hV).1,
    ← Lp.norm_toLp _ (hF.sub hU),← Lp.norm_toLp _ hG,← Lp.norm_toLp _ hU,← Lp.norm_toLp _ (hG.sub hV),
    MemLp.toLp_sub hF hU,MemLp.toLp_sub hG hV]
  have he (f g u v : FIO.Scalar) :
      ⟪g,f⟫_ℂ - ⟪v,u⟫_ℂ = ⟪g,f-u⟫_ℂ + ⟪g-v,u⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right]
    abel
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (hb _ _) (hb _ _))

namespace Comparison
variable (hc : Comparison Q ε R₀ u)
include hc

theorem substitution (ν : Sphere) (v w : D) :
    Integrable (fun x => chartJac u ν x • ⟪frozen u ν w x,frozen u ν v x⟫_ℂ) volume ∧
    ⟪w.val,v.val⟫_ℂ = ∫ x, chartJac u ν x • ⟪frozen u ν w x,frozen u ν v x⟫_ℂ := by
  have hd (x : Space) (_ : x ∈ (univ : Set Space)) :
      HasFDerivWithinAt (Φ u ν) (fderiv ℝ (Φ u ν) x) univ x :=
    ((hc.center ν).smooth.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  have hb : Function.Bijective (Φ u ν) := by
    obtain ⟨U,hu⟩ := hc.charts.1 ν
    rw [← hu]
    exact U.bijective
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ hd hb.1.injOn (fun y => ⟪inverse w y,inverse v y⟫_ℂ)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hd hb.1.injOn (fun y => ⟪inverse w y,inverse v y⟫_ℂ)
  rw [image_univ,hb.2.range_eq,integrableOn_univ,integrableOn_univ] at hi
  rw [image_univ,hb.2.range_eq,setIntegral_univ,setIntegral_univ] at he
  exact ⟨hi.mp (pair_integrable (inverse_mem v) (inverse_mem w)),(inverse_pair v w).symm.trans he⟩

theorem frozen_pair (ν : Sphere) (v w : D) :
    ‖pair (frozen u ν v) (frozen u ν w) - ⟪w.val,v.val⟫_ℂ‖ ≤
      10 * (kappa u).toReal * ‖v.val‖ * ‖w.val‖ := by
  obtain ⟨hi,he⟩ := hc.substitution ν v w
  have hv := hc.frozen_mem ν v
  have hw := hc.frozen_mem ν w
  obtain ⟨hint,hholder⟩ := Heat.holder ENNReal.inv_two_add_inv_two hw hv
  rw [he,pair,← integral_sub (pair_integrable hv hw) hi]
  have hk : 0 ≤ 4 * (kappa u).toReal := by positivity
  refine (norm_integral_le_of_norm_le (hint.const_mul (4 * (kappa u).toReal)) ?_).trans ?_
  · filter_upwards with x
    rw [show ∀ z : ℂ, z - chartJac u ν x • z = (1-chartJac u ν x) • z from
      fun z => by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hc.jac_close ν x) (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_nonneg _) hk
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul (hc.frozen_norm ν w)
    (hc.frozen_norm ν v) lpNorm_nonneg (by positivity))) hk).trans ?_
  calc
    _ = (4 * (√(27/64:ℝ))⁻¹ ^ 2) * (kappa u).toReal * ‖v.val‖ * ‖w.val‖ := by ring
    _ ≤ _ := by
      rw [inv_pow,Real.sq_sqrt (by norm_num)]
      gcongr
      norm_num

end Comparison
end Curvature.Initial.ScalarAssembly
