import Curvature.Analysis.FiniteHolder
import Curvature.Fourier.Background.MixedIntegral
import Curvature.Measure.Polar
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integration in the harmonic-radius argument

The nonnegative radial formula for dimension three keeps the entire
extended range, without an integrability hypothesis. The other clauses
of `st:harmonic-a:bg-integration` use the finite Hölder product
`holder_finset_prod` and the integral inequality `Fourier.mixed_integral`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Real

noncomputable section

namespace Curvature.HarmonicBackground

section General

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y}

theorem norm_integral (F : X → E) : ‖∫ x, F x ∂μ‖ ≤ ∫ x, ‖F x‖ ∂μ :=
  norm_integral_le_integral_norm F

theorem tonelli [SFinite ν] {F : X × Y → ℝ≥0∞}
    (h : AEMeasurable F (μ.prod ν)) :
    (∫⁻ p, F p ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂μ :=
  lintegral_prod F h

theorem fubini [SFinite μ] [SFinite ν] {F : X × Y → E} (h : Integrable F (μ.prod ν)) :
    (∫ p, F p ∂μ.prod ν) = ∫ x, ∫ y, F (x,y) ∂ν ∂μ :=
  integral_prod F h

theorem dominated {F : ℕ → X → E} {f : X → E} {g : X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hg : Integrable g μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence g hm hg hb ht

omit [NormedSpace ℝ E] in
theorem squared_norm {f : X → E} (hm : AEStronglyMeasurable f μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg (‖f x‖))
    (hm.norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m : Measure E} [m.IsAddHaarMeasure] {S : Set E} {f : E → E}

theorem substitution {L : E → E →L[ℝ] E} (hS : MeasurableSet S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (L x) S x) (hi : InjOn f S) (g : E → ℝ≥0∞) :
    (∫⁻ y in f '' S, g y ∂m) =
      ∫⁻ x in S, ENNReal.ofReal |(L x).det| * g (f x) ∂m :=
  lintegral_image_eq_lintegral_abs_det_fderiv_mul m hS hd hi g

theorem open_substitution {U : Set E} (ho : IsOpen U) (hS : MeasurableSet S)
    (hsub : S ⊆ U) (hd : DifferentiableOn ℝ f U) (hi : InjOn f U) (g : E → ℝ≥0∞) :
    (∫⁻ y in f '' S, g y ∂m) =
      ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) ∂m :=
  substitution hS (fun _ hx => (hd.differentiableAt
    (ho.mem_nhds (hsub hx))).hasFDerivAt.hasFDerivWithinAt) (hi.mono hsub) g

end General

abbrev Three := EuclideanSpace ℝ (Fin 3)

theorem ball_volume (x : Three) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal ((max r 0)^3 * (4*π/3)) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (le_max_right _ _)]
  rw [show ENNReal.ofReal (max r 0) = ENNReal.ofReal r by simp, mul_comm 4 π]

theorem sphere_mass : (volume : Measure Three).toSphere univ = ENNReal.ofReal (4 * π) := by
  rw [Measure.toSphere_apply_univ, ball_volume]
  rw [show Module.finrank ℝ Three = 3 by simp [Three], max_eq_left zero_le_one,
    one_pow,one_mul,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 3)]
  exact congrArg ENNReal.ofReal (by push_cast; ring)

theorem radial_integral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Three, f ‖x‖) = ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (4*π*t^2) * f t := by
  have he (r : Ioi (0 : ℝ)) (x : sphere (0:Three) 1) :
      ‖r.val • x.val‖ = r.val := by
    rw [norm_smul,Real.norm_of_nonneg r.property.le,norm_eq_of_mem_sphere,mul_one]
  rw [← (measurePreserving_polar Three).lintegral_comp (f := fun x => f ‖x‖) (hf.comp measurable_norm)]
  simp only [he,show Module.finrank ℝ Three = 3 by simp [Three], Nat.reduceSub]
  have hm : Measurable (fun z : Ioi (0:ℝ) × sphere (0:Three) 1 => f z.1.val) :=
    hf.comp (measurable_subtype_coe.comp measurable_fst)
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const,sphere_mass]
  have hmf : Measurable (fun x : Ioi (0:ℝ) => f x) := hf.comp measurable_subtype_coe
  rw [lintegral_mul_const _ hmf,
    Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop) hmf]
  simp only [Pi.mul_apply]
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := 0)),
    ← lintegral_subtype_comap measurableSet_Ioi, ← lintegral_mul_const _
      (show Measurable (fun r : Ioi (0:ℝ) => ENNReal.ofReal (r.val^2) * f r.val) by fun_prop)]
  refine lintegral_congr fun t => ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ 4*π by positivity)]
  ac_rfl

theorem radius_map :
    Measure.map (fun x : Three => ‖x‖) volume =
      (volume.restrict (Ici (0:ℝ))).withDensity (fun t => ENNReal.ofReal (4*π*t^2)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_norm, radial_integral hf,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

end Curvature.HarmonicBackground
