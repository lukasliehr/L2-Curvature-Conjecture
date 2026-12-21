import Curvature.Analysis.CalderonZygmund.Strong.Rotation
import Curvature.Analysis.CalderonZygmund.Strong.Extension
import Curvature.Analysis.CalderonZygmund.Interpolation.Testing

/-!
# Averaging the directional signs in the Plancherel pairing

For `sc:cz:Lp`, use the Borel representatives of both transformed
classes. The integrable majorant on the product is the absolute
product in frequency, independent of direction. Only scalar pairings
are integrated over the unit ball.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal Topology Real RealInnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (pairing)

namespace Rotation

variable (f g : L2) (j : Fin 3)

theorem symbol_average (ξ : X) :
    (∫ v, Complex.I * (v j : ℂ) * sign v ξ ∂μ) = (mass : ℂ) * r j ξ := by
  have he (v : X) : Complex.I * (v j : ℂ) * sign v ξ =
      Complex.I * ((v j * (if ⟪v,ξ⟫ < 0 then (-1:ℝ) else 1) : ℝ) : ℂ) := by
    unfold sign
    split <;> simp
  simp_rw [he]
  rw [integral_const_mul,integral_complex_ofReal,formula,r,Complex.ofReal_mul,mul_left_comm]

private def value (z : X × X) :=
  sign z.1 z.2 * (𝓕 f : L2) z.2 * conj ((𝓕 g : L2) z.2)

private theorem measurable_value : Measurable (value f g) :=
  (measurable_sign.mul ((Lp.stronglyMeasurable (𝓕 f : L2)).measurable.comp measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable (𝓕 g : L2)).measurable.comp measurable_snd))

theorem pairing_measurable :
    Measurable (fun v => pairing ℂ ((signSymbol v).op f) g) := by
  simp_rw [Symbol.pairing_formula]
  exact ((measurable_value f g).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private def integrand (z : X × X) := Complex.I * (z.1 j : ℂ) * value f g z

private theorem product_mem : Integrable (integrand f g j) (μ.prod volume) := by
  have hf := (Lp.memLp (𝓕 f : L2)).norm
  have hg := (Lp.memLp (𝓕 g : L2)).norm
  have hm : Measurable (integrand f g j) :=
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      ((EuclideanSpace.proj j).continuous.measurable.comp measurable_fst))).mul (measurable_value f g)
  refine ((hf.integrable_mul hg).comp_snd μ).mono' hm.aestronglyMeasurable ?_
  have h : ∀ᵐ v ∂μ, v ∈ B := ae_restrict_mem measurableSet_ball
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  have hx := (PiLp.norm_apply_le z.1 j).trans (mem_ball_zero_iff.mp hz).le
  simp only [integrand,value,norm_mul,Complex.norm_I,Complex.norm_real,one_mul,
    norm_sign,RCLike.norm_conj,Pi.mul_apply]
  exact mul_le_of_le_one_left (by positivity) hx

theorem pairing_average :
    (∫ v, Complex.I * (v j : ℂ) * pairing ℂ ((signSymbol v).op f) g ∂μ) =
      (mass : ℂ) * pairing ℂ (riesz j f) g := by
  have he := integral_integral_swap (f := fun v ξ => integrand f g j (v,ξ)) (product_mem f g j)
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only
    rw [Symbol.pairing_formula,← integral_const_mul]
    rfl
  · rw [riesz,Symbol.pairing_formula,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    have hx (v : X) : integrand f g j (v,ξ) =
        (Complex.I * (v j : ℂ) * sign v ξ) *
          ((𝓕 f : L2) ξ * conj ((𝓕 g : L2) ξ)) := by
      unfold integrand value; ring
    dsimp only
    simp_rw [hx]
    rw [integral_mul_const,symbol_average]
    change _ = (mass : ℂ) * (r j ξ * _ * _)
    ring

theorem pairing_estimate {M : ℝ≥0∞}
    (h : ∀ v, ‖pairing ℂ ((signSymbol v).op f) g‖ₑ ≤ M) :
    ‖pairing ℂ (riesz j f) g‖ₑ ≤ M := by
  have hp := ENNReal.ofReal_pos.mpr mass_pos
  apply (ENNReal.mul_le_mul_iff_right hp.ne' ENNReal.ofReal_ne_top).mp
  have he : ‖(mass : ℂ)‖ₑ = ENNReal.ofReal mass := by
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg mass_pos.le]
  rw [← he,← enorm_mul,← pairing_average,he]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← coordinate_mass j,ofReal_integral_eq_lintegral_ofReal (coordinate_mem j)
      (.of_forall fun _ => abs_nonneg _),← lintegral_mul_const M
        (show Measurable (fun v : X => ENNReal.ofReal |v j|) from
         (EuclideanSpace.proj j).continuous.abs.measurable.ennreal_ofReal)]
  refine lintegral_mono fun v => ?_
  rw [enorm_mul,← ofReal_norm (Complex.I * _),norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_right (h v) _

end Rotation

theorem riesz_estimate {p : ℝ} (hp : 1 < p)
    (hs : ∀ v, Strong.Estimate (signSymbol v).op p (b p)) (j : Fin 3) :
    Strong.Estimate (riesz j) p (b p) := by
  intro f
  apply testing hp
  intro g _ _ _ hg
  rw [← eLpNorm_congr_ae hg.coeFn_toLp]
  refine Rotation.pairing_estimate f (hg.toLp _) j fun v => ?_
  exact (pairing_bound hp _ _).trans (mul_le_mul_left (hs v f) _)

end Curvature.Elliptic.CZ
