import Curvature.Initial.SelectedUnscaled.Order

/-!
# Metric estimates with prefactor one

Apply the energy inequalities to the scaled input. The inverse
estimate uses the pair norm below the sum of the two norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.SelectedUnscaled
open FIO.Spectral (Energy)
open Parabolic.Graph (Field)
open Inversion (Data Seed)
open CauchyRows (Rows scale first)
open EnergyMap (J₁ synthesis synthesis₂ E₂)
open EnergyComparison (E Eg Dg)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000


variable {g gbar : Field} {u : Seed} {R₀ : ℝ} {D : Data g gbar u R₀}
    (r : Rows D 4)

open EnergyMap (base cost)
open CauchyRows (power square)

theorem enorm_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (v : V) :
    ‖(cF:ℂ) • v‖ₑ = ENNReal.ofReal cF * ‖v‖ₑ := by
  rw [enorm_smul,← ofReal_norm,cF_norm]

theorem pair_le (v : FIO.H) : ‖v‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  have hh := CauchyRows.scale_le (scale.symm v)
  rw [CauchyRows.norm_eq,scale.apply_symm_apply] at hh
  have he := ENNReal.ofReal_le_ofReal hh
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at he
  simpa only [ofReal_norm] using he

theorem cost_pos : 0 < cost 4 := by unfold cost; positivity

theorem power_norm (h : FIO.X₁) :
    ‖power (input₂ h)‖ₑ = ENNReal.ofReal cF * ‖FIO.radius h‖ₑ := by
  rw [← ofReal_norm,← square.norm_map,scaled_radius,ofReal_norm,enorm_scale]

variable (hr : EnergyMap.Estimates r)
include hr

theorem forward (h : FIO.H) :
    max (E (Q r h)) (Eg g (Q r h)) ≤ ENNReal.ofReal (cF * cost 4) * ‖h‖ₑ := by
  have he := hr.forward (scale.symm ((cF:ℂ) • h))
  rw [scale.apply_symm_apply,enorm_scale,← mul_assoc,← ENNReal.ofReal_mul cost_pos.le,
    mul_comm (cost 4)] at he
  rw [scaled_input]
  exact he

theorem gradient (h : FIO.H) :
    MetricCoefficients.oneNorm g (Q r h).fst.gradient ≤
      ENNReal.ofReal (cF * cost 4) * ‖h‖ₑ :=
  le_self_add.trans ((le_max_right ..).trans (forward r hr h))

theorem forward₂ (h : FIO.X₁) :
    max (EnergyComparison.D (Q r (FIO.value h))) (Dg g (Q r (FIO.value h))) ≤
      ENNReal.ofReal (cF * cost 4) * ‖FIO.radius h‖ₑ := by
  have he := hr.forward₂ (input₂ h)
  rw [← second_formula r,lift_forward,power_norm,← mul_assoc,
    ← ENNReal.ofReal_mul cost_pos.le,mul_comm (cost 4)] at he
  exact he

theorem reverse₂ (h : FIO.X₁) :
    ‖FIO.radius h‖ₑ ≤ ENNReal.ofReal (cost 4 / cF) * Dg g (Q r (FIO.value h)) := by
  have hf : EnergyComparison.D (Q r (FIO.value h)) < ⊤ :=
    (EnergyMap.base_iff _).mp ⟨_,lift_forward r h⟩
  obtain ⟨x,hx,he⟩ := hr.inverse₂ _ (Or.inl hf)
  rw [← lift_forward,second_formula,EnergyMap.lift_forward,(synthesis r).symm_apply_apply] at hx
  obtain rfl := CauchyRows.value_injective hx
  have ht := (pair_le _).trans (he.trans (mul_le_mul_right (min_le_right ..) _))
  rw [scaled_radius,enorm_scale] at ht
  have hh := mul_le_mul_right ht (ENNReal.ofReal cF⁻¹)
  rw [← mul_assoc,← ENNReal.ofReal_mul (inv_pos.mpr cF_pos).le,inv_mul_cancel₀ cF_pos.ne',
    ENNReal.ofReal_one,one_mul,← mul_assoc,← ENNReal.ofReal_mul (inv_pos.mpr cF_pos).le,
    ← div_eq_inv_mul] at hh
  exact hh

end Curvature.Initial.SelectedUnscaled
