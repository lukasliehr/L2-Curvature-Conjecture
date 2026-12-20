import Curvature.Sobolev.Operators
import Curvature.Sobolev.SchwartzCoordinates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Power bounds and coordinate derivatives

Part 3, Lemmas 11.2, 11.5 and 11.6. For Lemma 11.4
(`st:xb-011:dense-extension`) the subspace statement, with uniqueness
among all extensions, is `Sobolev.extension_of_dense_submodule`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace Curvature

/-- Lemma 11.2 (`st:xb-011:threshold`). The extended integral can be infinite. -/
theorem power_threshold {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : X → ℝ≥0∞} (hh : AEMeasurable h μ) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    μ {x | ENNReal.ofReal t < h x} ≤ μ {x | ENNReal.ofReal t ≤ h x} ∧
    μ {x | ENNReal.ofReal t ≤ h x} ≤ ENNReal.ofReal (t ^ (-q)) * ∫⁻ x, (h x) ^ q ∂μ := by
  refine ⟨measure_mono (fun x hx ↦ show ENNReal.ofReal t ≤ h x from le_of_lt hx), ?_⟩
  have he : {x | ENNReal.ofReal t ≤ h x} = {x | ENNReal.ofReal t ^ q ≤ h x ^ q} :=
    Set.ext fun _ ↦ (ENNReal.rpow_le_rpow_iff hq).symm
  have hp := ENNReal.rpow_pos (p := q) (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top
  rw [he, ← ENNReal.ofReal_rpow_of_pos ht, ENNReal.rpow_neg, mul_comm, ← div_eq_mul_inv]
  exact meas_ge_le_lintegral_div (hh.pow_const q) hp.ne'
    (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)

/-- Lemma 11.5 (`st:xb-011:power-tail`), including the closed endpoint. -/
theorem power_tail {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r ↦ r ^ (-2 : ℝ)) (Ioi a) ∧
    IntegrableOn (fun r ↦ r ^ (-2 : ℝ)) (Ici a) ∧
    (∫ r in Ioi a, r ^ (-2 : ℝ)) = 1 / a ∧
    (∫ r in Ici a, r ^ (-2 : ℝ)) = 1 / a := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha
  have he : (∫ r in Ioi a, r ^ (-2 : ℝ)) = 1 / a := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) ha, show (-2:ℝ) + 1 = -1 by norm_num,
      Real.rpow_neg_one]
    ring
  exact ⟨hi, by unfold IntegrableOn; rwa [← restrict_Ioi_eq_restrict_Ici], he,
    by rwa [← restrict_Ioi_eq_restrict_Ici]⟩

theorem inverse_square_tail {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r ↦ (r ^ 2)⁻¹) (Ioi a) ∧
    IntegrableOn (fun r ↦ (r ^ 2)⁻¹) (Ici a) ∧
    (∫ r in Ioi a, (r ^ 2)⁻¹) = 1 / a ∧
    (∫ r in Ici a, (r ^ 2)⁻¹) = 1 / a := by
  have he : ∀ᵐ r ∂volume.restrict (Ioi a), r ^ (-2:ℝ) = (r ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.rpow_neg (ha.trans hr).le, Real.rpow_two]
  obtain ⟨hi, -, hh, -⟩ := power_tail ha
  unfold IntegrableOn
  rw [← restrict_Ioi_eq_restrict_Ici]
  have h := (integral_congr_ae he).symm.trans hh
  exact ⟨Integrable.congr hi he, Integrable.congr hi he, h, h⟩

open Sobolev

/-- Lemma 11.6 (`st:xb-011:mixed-partials`). Coordinate derivatives are
actual line derivatives, with the equality valid pointwise. -/
theorem mixed_coordinate_partials {d : ℕ} {U : Set (Domain d)} {φ : Domain d → ℝ}
    (ho : IsOpen U) (hf : ContDiffOn ℝ 2 φ U) {x : Domain d} (hx : x ∈ U) (i j : Fin d) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (axis j)) x (axis i) =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (axis i)) x (axis j) := by
  have hd := ((hf.fderiv_of_isOpen ho (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
    one_ne_zero).differentiableAt (ho.mem_nhds hx)
  have he (u v : Domain d) : lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y v) x u =
      directional [u, v] φ x := by
    have hh : (fun y ↦ lineDeriv ℝ φ y v) =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ φ y v) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact ((hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)).lineDeriv_eq_fderiv
    rw [hh.lineDeriv_eq, (hd.clm_apply (differentiableAt_const v)).lineDeriv_eq_fderiv]
    rfl
  rw [he, he]
  exact directional_perm (j := 2) ho (by simpa using hf) (by simp) (List.Perm.swap _ _ []) hx

end Curvature
