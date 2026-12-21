import Curvature.FIO.Homogeneous.Gradient

/-!
# The angular multipliers of the homogeneous derivatives

The three multipliers have unit square sum away from the origin.
A pair satisfying the three component identities has equal norms.
The relation is stable under convergence of both entries.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff Distributions
noncomputable section

namespace Curvature.FIO.Homogeneous
open Sobolev (L2Class axis l2_norm_sq l2_sq_integrable)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def m (j : Fin 3) (ξ : X) := Complex.I * (ξ j : ℂ) * (‖ξ‖⁻¹ : ℝ)

theorem m_zero (j : Fin 3) : m j 0 = 0 := by simp [m]

theorem m_bound (j : Fin 3) (ξ : X) : ‖m j ξ‖ ≤ 1 := by
  by_cases hx : ξ = 0
  · simp [hx,m_zero]
  have hn := norm_pos_iff.mpr hx
  rw [m,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hn.le),← div_eq_mul_inv]
  exact (div_le_one hn).mpr (PiLp.norm_apply_le ξ j)

theorem m_measurable (j : Fin 3) : Measurable (m j) := by
  unfold m
  fun_prop

theorem m_sum {ξ : X} (hx : ξ ≠ 0) : ∑ j, ‖m j ξ‖^2 = 1 := by
  simp only [m,norm_mul,Complex.norm_real,Complex.norm_I,one_mul,mul_pow,← Finset.sum_mul]
  rw [← PiLp.norm_sq_eq_of_L2,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    ← mul_pow,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_pow]

theorem m_radius (j : Fin 3) (ξ : X) (v : ℂ) :
    m j ξ * (‖ξ‖ • v) = (Complex.I * (ξ j : ℂ)) • v := by
  by_cases hx : ξ = 0
  · simp [hx,m_zero]
  rw [m,Complex.real_smul,smul_eq_mul,← mul_assoc,mul_assoc _ (↑(‖ξ‖⁻¹) : ℂ),
    ← Complex.ofReal_mul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),Complex.ofReal_one,mul_one]

def Related (v : Dot) (y : Scalar) : Prop :=
  ∀ j, ⇑(frequency (component j v)) =ᵐ[volume] fun ξ => m j ξ * frequency y ξ

namespace Related
variable {v w : Dot} {y z : Scalar} (hv : Related v y) (hw : Related w z)

include hv

theorem add (hw : Related w z) : Related (v+w) (y+z) := by
  intro j
  rw [map_add,map_add,map_add]
  filter_upwards [hv j,hw j,Lp.coeFn_add (frequency y) (frequency z),
    Lp.coeFn_add (frequency (component j v)) (frequency (component j w))] with ξ h₁ h₂ h₃ h₄
  rw [h₄,h₃,Pi.add_apply,Pi.add_apply,h₁,h₂,mul_add]

theorem smul (c : ℂ) : Related (c • v) (c • y) := by
  intro j
  rw [map_smul,map_smul,map_smul]
  filter_upwards [hv j,Lp.coeFn_smul c (frequency y),
    Lp.coeFn_smul c (frequency (component j v))] with ξ h₁ h₂ h₃
  rw [h₃,h₂,Pi.smul_apply,Pi.smul_apply,h₁,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem sub (hw : Related w z) : Related (v-w) (y-z) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using hv.add (hw.smul (-1))

theorem pointwise :
    ∀ᵐ ξ ∂volume, ∑ j, ‖frequency (component j v) ξ‖^2 = ‖frequency y ξ‖^2 := by
  filter_upwards [ae_all_iff.mpr hv,Measure.ae_ne volume (0:X)] with ξ hh hx
  simp only [hh,norm_mul,mul_pow,← Finset.sum_mul,m_sum hx,one_mul]

theorem norm : ‖y‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,← frequency.norm_map y,l2_norm_sq,← integral_congr_ae hv.pointwise,
    integral_finsetSum _ (fun j _ => l2_sq_integrable _)]
  simp_rw [← l2_norm_sq,LinearIsometryEquiv.norm_map]

theorem distance (hw : Related w z) : dist y z = dist v w := by
  rw [dist_eq_norm,dist_eq_norm,(hv.sub hw).norm]

theorem unique (hw : Related v z) : y = z :=
  dist_eq_zero.mp ((hv.distance hw).trans (dist_self _))

omit hv in
theorem limit {V : ℕ → Dot} {Y : ℕ → Scalar} (h : ∀ n, Related (V n) (Y n))
    (hV : Tendsto V atTop (𝓝 v)) (hY : Tendsto Y atTop (𝓝 y)) : Related v y := by
  intro j
  have hc := (frequency.continuous.tendsto _).comp ((component j).continuous.tendsto _ |>.comp hV)
  have he := (frequency.continuous.tendsto _).comp hY
  obtain ⟨i,hi,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  obtain ⟨k,hk,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp (he.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₁,h₂,ae_all_iff.mpr (fun n => h n j)] with ξ ha hb hξ
  exact tendsto_nhds_unique ((ha.comp hk.tendsto_atTop).congr'
    (.of_forall fun n => hξ (i (k n)))) (hb.const_mul _)

end Related

end Curvature.FIO.Homogeneous
