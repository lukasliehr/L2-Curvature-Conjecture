import Curvature.Measure.Polar
import Curvature.Measure.Coarea.Background.Extension
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volumes and positive radial integrals

For `st:xb-033:radial-volume`, use the dimension of the real
inner-product space so the same identities apply to the real line
and to Euclidean arrays. The radial function need only be measurable
on the positive ray, and the value at the centre is unrestricted.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal
noncomputable section

namespace Curvature.Strichartz

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def omega := volume.real (ball (0 : E) 1)

def sigma := (finrank ℝ E : ℝ) * omega E

theorem omega_pos : 0 < omega E :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem ofReal_omega : ENNReal.ofReal (omega E) = volume (ball (0 : E) 1) :=
  ENNReal.ofReal_toReal measure_ball_lt_top.ne

variable [Nontrivial E]

theorem sigma_pos : 0 < sigma E :=
  mul_pos (Nat.cast_pos.mpr (finrank_pos_iff.mpr inferInstance)) (omega_pos E)

omit [Nontrivial E] in
theorem sphere_mass : (volume : Measure E).toSphere univ = ENNReal.ofReal (sigma E) := by
  rw [sigma,Measure.toSphere_apply_univ,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ofReal_omega]

variable {E}

theorem ball_volume (x : E) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (omega E * r ^ finrank ℝ E) := by
  rw [Measure.addHaar_ball volume x hr.le,ENNReal.ofReal_mul (omega_pos E).le,
    ofReal_omega,mul_comm]

theorem volumes (x : E) {r : ℝ} (hr : 0 < r) :
    0 < volume (ball (0 : E) 1) ∧ volume (ball (0 : E) 1) < ⊤ ∧
    volume ({x} : Set E) = 0 ∧ volume (ball x r) = ENNReal.ofReal (omega E * r ^ finrank ℝ E) :=
  ⟨measure_ball_pos _ _ one_pos,measure_ball_lt_top,measure_singleton x,ball_volume x hr⟩

variable (E)

theorem radial {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x : E, φ ‖x‖) = ENNReal.ofReal (sigma E) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * φ r := by
  let S := sphere (0 : E) 1
  let m := (volume : Measure E).toSphere
  let ν := Measure.volumeIoiPow (finrank ℝ E - 1)
  have he (z : Ioi (0 : ℝ) × S) : φ ‖z.1.val • z.2.val‖ = φ z.1.val := by
    rw [norm_smul,norm_eq_of_mem_sphere z.2,Real.norm_of_nonneg (mem_Ioi.mp z.1.property).le,
      mul_one]
  rw [← (measurePreserving_polar E).lintegral_comp (show Measurable (fun x : E => φ ‖x‖) from hφ.comp measurable_norm)]
  change (∫⁻ z : Ioi (0 : ℝ) × S, φ ‖z.1.val • z.2.val‖ ∂ν.prod m) = _
  simp_rw [he]
  have hm : Measurable (fun z : Ioi (0 : ℝ) × S => φ z.1.val) :=
    hφ.comp (measurable_subtype_coe.comp measurable_fst)
  rw [lintegral_prod _ hm.aemeasurable]
  have hσ : m univ = ENNReal.ofReal (sigma E) := sphere_mass E
  simp only [lintegral_const,hσ,mul_comm _ (ENNReal.ofReal (sigma E))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold ν Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (show Measurable (fun t : Ioi (0 : ℝ) => φ t.val) from hφ.comp measurable_subtype_coe),
    ← lintegral_subtype_comap measurableSet_Ioi]
  rfl

theorem radial_integral {φ : Ioi (0 : ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    {F : E → ℝ≥0∞} (hF : ∀ x, ∀ hx : x ≠ 0, F x = φ ⟨‖x‖,norm_pos_iff.mpr hx⟩) :
    (∫⁻ x : E, F x) = ENNReal.ofReal (sigma E) *
      ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.val ^ (finrank ℝ E - 1)) * φ r ∂(volume : Measure ℝ).comap Subtype.val := by
  let g := Function.extend Subtype.val φ (fun _ => F 0)
  obtain ⟨hg,he,hz⟩ := Coarea.constant_extension measurableSet_Ioi hφ (F 0)
  have hf (x : E) : F x = g ‖x‖ := by
    by_cases hx : x = 0
    · subst x
      rw [norm_zero]
      exact (hz _ (by simp)).symm
    exact (hF x hx).trans (he ⟨_,norm_pos_iff.mpr hx⟩).symm
  rw [lintegral_congr hf,radial E (φ := g) hg,← lintegral_subtype_comap measurableSet_Ioi]
  exact congrArg (_ * ·) (lintegral_congr fun t => congrArg (ENNReal.ofReal (t.val ^ (finrank ℝ E - 1)) * ·) (he t))

end Curvature.Strichartz
