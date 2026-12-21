import Curvature.Restart.WeightedData.Remainder
import Curvature.Restart.WeightedData.Majorant

/-!
# Annular energy growth independent of the annulus

The time derivative of the energy is the integral of the remainder
after removal of two compact divergence terms. The budget for the
multiplier can be larger than the original slice bound.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def rate (Λ M B A : ℝ) :=
  ((Energy.bound Λ (max M A)).choose * 5) * sumCost Λ (max M A) B * max 1 (Λ^3)

theorem rate_nonneg (Λ M B A : ℝ) : 0 ≤ rate Λ M B A := by
  have hh := (Energy.bound Λ (max M A)).choose_spec.1
  have hs := sumCost_nonneg Λ (max M A) B
  unfold rate
  positivity

theorem Multiplier.enlarge {R A M : ℝ} {m : X → ℝ} (h : Multiplier R A m) (ha : A ≤ M) :
    Multiplier R M m := ⟨h.smooth,h.nonneg,h.compact,h.support,
      fun x hx => (h.gradient x hx).trans ha⟩

theorem Slice.enlarge {R Λ M A : ℝ} {g k : X → Mat} {n : X → ℝ} (h : Slice R Λ M g k n)
    (ha : M ≤ A) : Slice R Λ A g k n :=
  ⟨h.radius,h.metric,h.one.trans ha,h.g_smooth,h.k_smooth,h.n_smooth,h.symm,h.range,
    h.equation,h.size.trans (ENNReal.ofReal_le_ofReal ha)⟩

variable {R Λ M b t A : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {m : X → ℝ} {x : X}

namespace Evolution
variable (h : Evolution R Λ M b g k n)
include h


theorem enlarge (ha : M ≤ A) : Evolution R Λ A b g k n :=
  ⟨h.end_pos,fun _ ht => (h.slice _ ht).enlarge ha,h.g_smooth,h.k_smooth,h.n_smooth,
    h.dtg,h.dtk,h.momentum⟩

theorem derivative_integral (ht : t ∈ Ico 0 b) (hm : Multiplier R M m) :
    Integrable (remainderRate g k n m t) (vol (exterior R)) ∧
    HasDerivWithinAt (fun s => energy R (g s) (k s) m)
      (∫ x, remainderRate g k n m t x ∂vol (exterior R)) (Ici 0) t := by
  have hs := h.slice t ht
  have hz := (hs.wave_zero hm).add (hs.gauge_zero hm)
  let d := densityRate g k m t
  let f := fun x => waveFlux (g t) (k t) (n t) m x + gaugeFlux (g t) (k t) (n t) m x
  have he : remainderRate g k n m t =ᵐ[vol (exterior R)] d - f := by
    filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
    rw [Pi.sub_apply,show d x = _ from h.density_rate ht hx hm,add_sub_cancel_left]
  refine ⟨((h.integrable_rate hm ht).sub hz.1).congr he.symm,?_⟩
  erw [integral_congr_ae he,integral_sub (h.integrable_rate hm ht) hz.1,hz.2,sub_zero]
  exact h.energy_time hm ht

variable {B : ℝ}
theorem energy_rate (hB : 0 ≤ B)
    (hK : ∀ s ∈ Ico 0 b, lp (exterior R) (D 1 (k s)) 2 ≤ ENNReal.ofReal B) (A : ℝ)
    (m : X → ℝ) (hm : Multiplier R A m) (hw : ∀ x ∈ exterior R, m x ≤ weight x)
    (t : ℝ) (ht : t ∈ Ico 0 b) :
    ∃ d : ℝ, HasDerivWithinAt (fun s => energy R (g s) (k s) m) d (Ici 0) t ∧
      |d| ≤ rate Λ M B A * (1 + energy R (g t) (k t) m) := by
  let L := max M A
  have he := h.enlarge (le_max_left M A)
  have hc := hm.enlarge (le_max_right M A)
  have hs := he.slice t ht
  obtain ⟨hi,hd⟩ := he.derivative_integral ht hc
  refine ⟨_,hd,?_⟩
  let C := (Energy.bound Λ L).choose
  have hp : 0 ≤ C := (Energy.bound Λ L).choose_spec.1
  obtain ⟨hmj,hJ⟩ := hs.majorant_integral hc hB (hK t ht)
  have hpt : ∀ᵐ x ∂vol (exterior R), |remainderRate g k n m t x| ≤
      C * 5 * squareMajorant (g t) (k t) (n t) m x := by
    filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
    let z : Energy.Sample Λ L := ⟨R,b,g,k,n,m,t,x,he,ht,hx,hc,hw x hx⟩
    rw [mul_assoc]
    exact ((Energy.bound Λ L).choose_spec.2 z).trans (mul_le_mul_of_nonneg_left (square_le ..) hp)
  have hj := integral_mono_ae hi.abs (hmj.const_mul (C*5)) hpt
  rw [integral_const_mul] at hj
  have h₀ := zero_lt_one.trans_le hs.metric.lower
  have hu := (energy_comparison hs.g_smooth hs.k_smooth hs.metric hc).1
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)] at hu
  have hy : 1 + sizeSq R (g t) (k t) m ≤ max 1 (Λ^3) *
      (1 + energy R (g t) (k t) m) := by
    rw [max_eq_right (one_le_pow₀ hs.metric.lower),mul_add,mul_one]
    exact add_le_add (one_le_pow₀ hs.metric.lower) hu
  refine (abs_integral_le_integral_abs).trans (hj.trans ((mul_le_mul_of_nonneg_left
    (hJ.trans (mul_le_mul_of_nonneg_left hy (sumCost_nonneg ..)))
      (mul_nonneg hp (by norm_num))).trans_eq ?_))
  unfold rate C L
  ring

end Evolution
end Curvature.Restart.Exterior
