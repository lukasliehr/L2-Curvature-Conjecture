import Curvature.Initial.TangentialAdjoints.Fields

/-!
# Two tangential integrations by parts

Lemma `st:initial-dd:twice-lemma`. The integrands are extended
by zero from U to the original metric domain. No choice of values
for the amplitudes outside U affects the integral. The first
divergence of a C² input is an admissible C¹ input for the second
identity, including when U is empty.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Data
open Parabolic.Graph (Ambient)

variable {M : Metric} (D : Data M) {F : Ambient → ℂ} {V : Ambient → Ambient}

def integrand (B : Ambient → ℂ) := extend D.U (D.osc * B)
def pairing (B : Ambient → ℂ) := ∫ x, D.integrand B x ∂M.volumeG

theorem pairing_eq (B : Ambient → ℂ) :
    D.pairing B = ∫ x in D.U, (D.osc * B) x ∂M.volumeG :=
  integral_indicator D.open_U.measurableSet

theorem integrable_on (hf : ContinuousOn F D.U) (hc : IsCompact (support D.U F)) :
    IntegrableOn (D.osc * F) D.U M.volumeG := by
  refine M.integrable_compact D.open_U D.U_subset hc inter_subset_left
    (D.osc_regular.continuousOn.mul hf) fun x hx => ?_
  rw [Pi.mul_apply,zero_off_support hx,mul_zero]

theorem integrable (hf : ContinuousOn F D.U) (hc : IsCompact (support D.U F)) :
    Integrable (D.integrand F) M.volumeG :=
  (integrable_indicator_iff D.open_U.measurableSet).mpr (D.integrable_on hf hc)

theorem integrand_compact (hf : ContinuousOn F D.U) (hc : IsCompact (support D.U F)) :
    Continuous (D.integrand F) ∧ HasCompactSupport (D.integrand F) := by
  have he : IsCompact (support D.U (D.osc * F)) :=
    (compact_of_zero_off hc inter_subset_left
      (fun x hx => by rw [Pi.mul_apply,zero_off_support hx,mul_zero])).1
  have hh := extended_regular D.open_U he
    (contDiffOn_zero.mpr (D.osc_regular.continuousOn.mul hf))
  exact ⟨hh.1.continuous,hh.2.1⟩

theorem adjoint_continuous (hv : ContDiffOn ℝ 2 V D.U) (hf : ContDiffOn ℝ 1 F D.U) :
    ContinuousOn (M.complexDiv (multiple F V)) D.U :=
  (D.adjoint_regular (by norm_num : (0:ℕ∞ω)+1 ≤ 2) hv hf).continuousOn

theorem adjoint_integrable (hv : ContDiffOn ℝ 2 V D.U) (hf : ContDiffOn ℝ 1 F D.U)
    (hc : IsCompact (support D.U F)) :
    Integrable (D.integrand (M.complexDiv (multiple F V))) M.volumeG :=
  D.integrable (D.adjoint_continuous hv hf) (D.adjoint_support hc V).1

theorem product_identity {c : ℝ} (hv : ContDiffOn ℝ 2 V D.U) (hf : ContDiffOn ℝ 1 F D.U)
    {x : Ambient} (hx : x ∈ D.U) (hφ : fderiv ℝ D.Φ x (V x) = c) :
    M.complexDiv (multiple (D.osc * F) V) x =
      (D.osc * M.complexDiv (multiple F V)) x + Complex.I * (c:ℂ) * (D.osc * F) x := by
  have hd := (hf.contDiffAt (D.open_U.mem_nhds hx)).differentiableAt one_ne_zero
  have ho := (D.osc_regular.contDiffAt (D.open_U.mem_nhds hx)).differentiableAt one_ne_zero
  have hdv := (hv.contDiffAt (D.open_U.mem_nhds hx)).differentiableAt (by norm_num)
  rw [M.complex_product (ho.mul hd) hdv,Pi.mul_apply,Pi.mul_apply,M.complex_product hd hdv,
    (ho.hasFDerivAt.mul hd.hasFDerivAt).fderiv,add_apply,smul_apply,smul_apply,
    D.osc_derivative hx.1,hφ]
  simp only [smul_eq_mul]
  ring

/-- A constant nonzero phase derivative along a real field suffices. -/
theorem adjoint {c : ℝ} (hc : c ≠ 0) (hv : ContDiffOn ℝ 2 V D.U)
    (hφ : ∀ x ∈ D.U, fderiv ℝ D.Φ x (V x) = c)
    (hf : ContDiffOn ℝ 1 F D.U) (hk : IsCompact (support D.U F)) :
    D.pairing F = Complex.I / c * D.pairing (M.complexDiv (multiple F V)) := by
  have hw := multiple_regular (F := D.osc * F) (D.osc_regular.mul hf) (hv.of_le (by norm_num : (1:ℕ∞ω) ≤ 2))
  have hz := M.integral_complexDiv D.open_U D.U_subset hk inter_subset_left hw.1 hw.2
    (fun x hx => multiple_zero (by rw [Pi.mul_apply,zero_off_support hx,mul_zero]) V)
  have he : EqOn (M.complexDiv (multiple (D.osc * F) V))
      (fun x => (D.osc * M.complexDiv (multiple F V)) x +
        Complex.I * (c:ℂ) * (D.osc * F) x) D.U :=
    fun x hx => D.product_identity hv hf hx (hφ x hx)
  have hi := D.integrable_on (D.adjoint_continuous hv hf) (D.adjoint_support hk V).1
  rw [setIntegral_congr_fun D.open_U.measurableSet he,
    integral_add hi ((D.integrable_on hf.continuousOn hk).const_mul _),
    integral_const_mul,← D.pairing_eq,← D.pairing_eq] at hz
  rw [eq_neg_of_add_eq_zero_left hz]
  have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  field_simp
  linear_combination D.pairing F * Complex.I_sq

theorem first_adjoint (hf : ContDiffOn ℝ 1 F D.U) (hc : IsCompact (support D.U F)) :
    D.pairing F = -Complex.I / D.frequency' * D.pairing (D.adjoint₁ F) := by
  rw [D.adjoint (neg_ne_zero.mpr D.positive'.ne') D.A₁_regular
    (fun _ hx => D.phase_A₁ hx) hf hc,Complex.ofReal_neg,div_neg,neg_div]
  rfl

theorem second_adjoint (hf : ContDiffOn ℝ 1 F D.U) (hc : IsCompact (support D.U F)) :
    D.pairing F = Complex.I / D.frequency * D.pairing (D.adjoint₂ F) :=
  D.adjoint D.positive.ne' D.A₂_regular (fun _ hx => D.phase_A₂ hx) hf hc

theorem twice_integrable (hf : ContDiffOn ℝ 2 F D.U) (hc : IsCompact (support D.U F)) :
    Integrable (D.integrand F) M.volumeG ∧
      Integrable (D.integrand (D.adjoint₁ F)) M.volumeG ∧
      Integrable (D.integrand (D.adjoint₂ (D.adjoint₁ F))) M.volumeG := by
  obtain ⟨hg,hk,_⟩ := D.adjoint₁_compact hf hc
  exact ⟨D.integrable hf.continuousOn hc,D.integrable hg.continuousOn hk,
    D.adjoint_integrable D.A₂_regular hg hk⟩

theorem twice (hf : ContDiffOn ℝ 2 F D.U) (hc : IsCompact (support D.U F)) :
    D.pairing F = -Complex.I / D.frequency' * D.pairing (D.adjoint₁ F) ∧
      D.pairing F = 1 / ((D.frequency:ℂ) * D.frequency') *
        D.pairing (D.adjoint₂ (D.adjoint₁ F)) := by
  obtain ⟨hg,hk,_⟩ := D.adjoint₁_compact hf hc
  have h := D.first_adjoint (hf.of_le (by norm_num)) hc
  refine ⟨h,?_⟩
  rw [h,D.second_adjoint hg hk,← mul_assoc,div_mul_div_comm,neg_mul,
    Complex.I_mul_I,neg_neg,mul_comm (D.frequency':ℂ)]

end Curvature.Initial.Double.Data
