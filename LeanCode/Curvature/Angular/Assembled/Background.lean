import Curvature.Fourier.Background.Dominated
import Curvature.Fourier.Background.MeasureRules
import Curvature.Measure.Affine
import Curvature.Measure.Coarea.Polar
import Curvature.Measure.Coarea.Polar.Metric
import Curvature.Measure.Representative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Integration and differentiation for the error maps

Remark `st:active-error:assembled:background`. Item (3) collects Fubini, Cauchy–Schwarz for
lengths and sums, representatives, polar coordinates and the reflection of the sphere. The
Tonelli theorem is `Curvature.Fourier.tonelli`, the convergence theorem is
`Curvature.Fourier.dominated_integration`. Items (4), (5), (13), (16) and (18) are the scalar
Hilbert space, the derivative of the exponential, ball volumes, orthogonal maps with Fatou's
lemma, and completeness with dominated convergence.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology
noncomputable section

namespace Curvature.Angular.Assembled.Background

section Integration
variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Item (3), Bochner Fubini in both orders. The inner integral is zero on the sections that are
not integrable. -/
theorem fubini [SFinite μ] [SFinite ν] [NormedSpace ℝ E] {f : X × Y → E}
    (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x,y) ∂ν ∂μ ∧ ∫ z, f z ∂μ.prod ν = ∫ y, ∫ x, f (x,y) ∂μ ∂ν ∧
      (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧ Integrable (fun x => ∫ y, f (x,y) ∂ν) μ ∧
      ∀ x, ¬ Integrable (fun y => f (x,y)) ν → ∫ y, f (x,y) ∂ν = 0 :=
  ⟨integral_prod f hf,integral_prod_symm f hf,hf.prod_right_ae,hf.integral_prod_left,
    fun _ h => integral_undef h⟩

/-- Item (3), Cauchy–Schwarz for the product of two lengths. -/
theorem length_product {f : X → E} {g : X → F} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.enorm hg.enorm
  simp only [Pi.mul_apply] at h
  rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,ENNReal.toReal_ofNat]

/-- Item (3), Cauchy–Schwarz for sums, the case of the counting measure. -/
theorem length_sum {ι : Type*} (a b : ι → ℝ≥0∞) :
    ∑' i, a i * b i ≤ (∑' i, a i ^ (2:ℝ)) ^ (1/2:ℝ) * (∑' i, b i ^ (2:ℝ)) ^ (1/2:ℝ) := by
  letI : MeasurableSpace ι := ⊤
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ι)
    Real.HolderConjugate.two_two (f := a) (g := b) measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable
  simpa only [Pi.mul_apply,lintegral_count] using h

/-- Item (3), a Borel representative of a complex class of the completed measure. -/
theorem representative {f : NullMeasurableSpace X μ → ℂ}
    (hf : AEStronglyMeasurable f μ.completion) :
    ∃ g : X → ℂ, Measurable g ∧ f =ᵐ[μ] g := by
  have h : AEStronglyMeasurable (α := X) f μ := aestronglyMeasurable_of_completion hf
  exact ⟨h.mk f,h.stronglyMeasurable_mk.measurable,h.ae_eq_mk⟩

/-- Item (4), the scalar space `L²` with the pairing `∫ F conj(G)` is a Hilbert space. -/
theorem hilbert : CompleteSpace (Lp ℂ 2 μ) ∧ ∀ f g : Lp ℂ 2 μ,
    Integrable (fun x => f x * conj (g x)) μ ∧ ∫ x, f x * conj (g x) ∂μ = ⟪g,f⟫_ℂ ∧
      ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  refine ⟨inferInstance,fun f g => ⟨?_,?_,?_⟩⟩
  · simpa only [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℂ) g f
  · simp only [L2.inner_def,RCLike.inner_apply]
  · have h := L2.inner_def (𝕜 := ℂ) f f
    rw [inner_self_eq_norm_sq_to_K] at h
    have he : ∀ x, ⟪f x,f x⟫_ℂ = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    simp only [he,integral_complex_ofReal] at h
    refine Complex.ofReal_injective (Eq.trans ?_ h)
    norm_cast

/-- Item (16), Fatou's lemma. -/
theorem fatou {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    ∫⁻ x, liminf (fun n => f n x) atTop ∂μ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

/-- Item (18), completeness of the class spaces. -/
theorem complete [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] : CompleteSpace (Lp E p μ) :=
  inferInstance

/-- Item (18), dominated convergence of real integrals. -/
theorem dominated {q : ℕ → X → ℝ} {l G : X → ℝ} (hq : ∀ n, AEStronglyMeasurable (q n) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => q n x) atTop (𝓝 (l x))) (hG : Integrable G μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |q n x| ≤ G x) :
    Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 (∫ x, l x ∂μ)) :=
  tendsto_integral_of_dominated_convergence G hq hG hb hl

end Integration

section Space

/-- Item (3), polar coordinates `dξ = λ² dλ dω` with sphere mass `4π`, for nonnegative and for
absolutely integrable complex functions. -/
theorem polar : σ univ = ENNReal.ofReal (4 * π) ∧
    (∀ {f : Space → ℝ≥0∞}, Measurable f → ∫⁻ ξ, f ξ =
      ∫⁻ ω : Sphere, (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) * f (r • (ω : Space))) ∂σ) ∧
    ∀ {f : Space → ℂ}, Measurable f → Integrable f → ∫ ξ, f ξ =
      ∫ ω : Sphere, (∫ r in Ioi (0:ℝ), r ^ 2 • f (r • (ω : Space))) ∂σ :=
  ⟨sphere_mass_ennreal,fun hf => (Coarea.Polar.polar_nonneg hf).2.1,
    fun hf hi => (Coarea.Polar.polar_complex hf hi).2.1⟩

/-- Item (3), the antipodal map preserves the area of the sphere. -/
theorem antipodal : MeasurePreserving (fun ω : Sphere => -ω) σ σ := by
  have h := measurePreserving_rotate (LinearIsometryEquiv.neg ℝ)
  exact h

/-- Item (13), the volume of a ball. -/
theorem ball_volume {r : ℝ} (hr : 0 < r) :
    volume (ball (0:Space) r) = ENNReal.ofReal (4 * π / 3 * r ^ 3) ∧
      volume (ball (0:Space) r) < ⊤ ∧ volume.real (ball (0:Space) r) = 4 * π / 3 * r ^ 3 := by
  have h : volume (ball (0:Space) r) = ENNReal.ofReal (4 * π / 3 * r ^ 3) := by
    rw [EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨h,h ▸ ENNReal.ofReal_lt_top,?_⟩
  rw [Measure.real,h,ENNReal.toReal_ofReal (by positivity)]

/-- Item (16), orthogonal linear maps preserve the volume. -/
theorem orthogonal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (Q : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving Q := Q.measurePreserving

end Space

section Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {u' : E →L[ℝ] ℝ}
    {s : Set E} {x : E}

/-- The derivative `h ↦ i λ e^{iλu} du(h)` of an exponential. -/
def phaseDerivative (l : ℝ) (u : E → ℝ) (u' : E →L[ℝ] ℝ) (x : E) : E →L[ℝ] ℂ :=
  Complex.exp (Complex.I * (l * u x : ℝ)) • ((Complex.I * l) • Complex.ofRealCLM.comp u')

theorem phaseDerivative_apply (l : ℝ) (h : E) : phaseDerivative l u u' x h =
    Complex.exp (Complex.I * (l * u x : ℝ)) * (Complex.I * l * u' h) := rfl

/-- Item (5) at a cap. -/
theorem exponential_within (l : ℝ) (h : HasFDerivWithinAt u u' s x) :
    HasFDerivWithinAt (fun y => Complex.exp (Complex.I * (l * u y : ℝ)))
      (phaseDerivative l u u' x) s x := by
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt x
    (h.const_mul l)).const_mul Complex.I
  refine hd.cexp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [phaseDerivative,mul_assoc]

/-- Item (5) in the interior. -/
theorem exponential (l : ℝ) (h : HasFDerivAt u u' x) :
    HasFDerivAt (fun y => Complex.exp (Complex.I * (l * u y : ℝ))) (phaseDerivative l u u' x) x :=
  hasFDerivWithinAt_univ.mp (exponential_within l h.hasFDerivWithinAt)

end Exponential
end Curvature.Angular.Assembled.Background
