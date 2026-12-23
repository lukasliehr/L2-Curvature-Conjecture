import Curvature.Connection.Setting.Scalar
import Curvature.Measure.Coarea.NullMeasures

/-!
# Signed optical phases

For the fixed phases of `st:strategyoftheproof:bootstrap` and the phase pair of
`st:fd156-1:product`. A phase `u` of sign `σ = ±1` solves `T u = -σ |∇u|` with `|∇u| > 0`. Then
`w = -σ u` is an increasing optical phase, so that the levels of `u` are levels of `w` with the
measures `n dt dA` of the null setting. The normalized generator is `ℓ = T + σ ∇u/|∇u|`, and
`du = σ |∇u| ℓ♭`. The sublevels of `w` have the outward differential `dw = -|∇u| ℓ♭`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Coarea

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u f : M → ℝ} {σ : ℝ}

/-- The length of the spatial gradient. -/
def slope (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t f : M → ℝ) (p : M) : ℝ :=
  √(g p (sliceGradient I g t f p) (sliceGradient I g t f p))

/-- The function `w = -σ u` of a phase with sign `σ`. -/
def oriented (σ : ℝ) (u : M → ℝ) (p : M) : ℝ := -σ * u p

omit [FiniteDimensional ℝ E] in
theorem mvfderiv_scale (c : ℝ) {p : M} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) :
    mvfderiv I (fun q => c * f q) p = c • mvfderiv I f p := by
  have h := mvfderiv_mul (mdifferentiableAt_const (c := c)) hf
  rw [mvfderiv_const,smul_zero,add_zero] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem sliceGradient_scale (c : ℝ) {p : M} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) :
    sliceGradient I g t (fun q => c * f q) p = c • sliceGradient I g t f p := by
  rw [sliceGradient,gradient,mvfderiv_scale c hf,map_smul,smul_apply,sliceGradient,gradient,
    smul_add,smul_assoc]

omit [FiniteDimensional ℝ E] in
theorem slope_scale (c : ℝ) {p : M} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) :
    slope I g t (fun q => c * f q) p = |c| * slope I g t f p := by
  rw [slope,sliceGradient_scale c hf,map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,Real.sqrt_mul (mul_self_nonneg c),Real.sqrt_mul_self_eq_abs]
  rfl

/-- One phase of sign `σ` on a temporal slab. -/
structure SignedPhase (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (P : J → Type*) [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] (j : ∀ r, P r → M) (σ : ℝ) (u : M → ℝ) : Prop
    extends TemporalSlab (V := V) I g J t P j where
  smooth_t : SmoothScalar I t
  smooth_u : SmoothScalar I u
  sign : σ = -1 ∨ σ = 1
  slope_pos : ∀ p, 0 < slope I g t u p
  signed : ∀ p, mvfderiv I u p (normal I g t p) = -σ * slope I g t u p

namespace SignedPhase

variable {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : SignedPhase (V := V) I g J t P j σ u)

include h

theorem sign_sq : σ * σ = 1 := by
  rcases h.sign with h | h <;> rw [h] <;> norm_num

theorem sign_abs : |σ| = 1 := by
  rcases h.sign with h | h <;> rw [h] <;> norm_num

theorem sign_ne : σ ≠ 0 := by
  rcases h.sign with h | h <;> rw [h] <;> norm_num

theorem smooth_oriented : SmoothScalar I (oriented σ u) := (SmoothScalar.constant _).mul h.smooth_u

variable [IsManifold I ∞ M]

theorem oriented_deriv (p : M) : mvfderiv I (oriented σ u) p = -σ • mvfderiv I u p :=
  mvfderiv_scale _ (h.smooth_u.mdifferentiable p)

theorem oriented_gradient (p : M) :
    sliceGradient I g t (oriented σ u) p = -σ • sliceGradient I g t u p :=
  sliceGradient_scale _ (h.smooth_u.mdifferentiable p)

theorem oriented_slope (p : M) : slope I g t (oriented σ u) p = slope I g t u p :=
  (slope_scale _ (h.smooth_u.mdifferentiable p)).trans (by rw [abs_neg,h.sign_abs,one_mul])

/-- The function `-σ u` is a phase in the sense of the null setting. -/
theorem null : NullSetting (V := V) I g J t P j (oriented σ u) where
  toTemporalSlab := h.toTemporalSlab
  smooth_t := h.smooth_t
  smooth_u := h.smooth_oriented
  regular p hp := by
    have H := h.slope_pos p
    rw [← h.oriented_slope p,slope,hp] at H
    simp at H

theorem null_b (p : M) : h.null.b p = (slope I g t u p)⁻¹ :=
  congrArg Inv.inv (h.oriented_slope p)

/-- The signed equation is the optical equation of `-σ u`. -/
theorem optical : h.null.Optical := fun p => by
  rw [h.null_b,inv_inv]
  change mvfderiv I (oriented σ u) p (normal I g t p) = _
  rw [h.oriented_deriv,smul_apply,h.signed,smul_eq_mul,← mul_assoc,neg_mul_neg,h.sign_sq,one_mul]

theorem null_N (p : M) : h.null.N p = (σ / slope I g t u p) • sliceGradient I g t u p := by
  rw [NullSetting.N,h.null_b]
  change -(slope I g t u p)⁻¹ • sliceGradient I g t (oriented σ u) p = _
  rw [h.oriented_gradient,smul_smul,neg_mul_neg,div_eq_inv_mul]

/-- The generator is `ℓ = T + σ ∇u/|∇u|`. -/
theorem null_L (p : M) :
    h.null.L p = normal I g t p + (σ / slope I g t u p) • sliceGradient I g t u p :=
  congrArg (normal I g t p + ·) (h.null_N p)

/-- `dw = -|∇u| ℓ♭` for `w = -σ u`. -/
theorem outward (p : M) (x : TangentSpace I p) :
    mvfderiv I (oriented σ u) p x = -(slope I g t u p * g p (h.null.L p) x) := by
  rw [h.null.L_dual h.optical,h.null_b]
  have hp := (h.slope_pos p).ne'
  field_simp

/-- `du = σ |∇u| ℓ♭`. -/
theorem differential (p : M) (x : TangentSpace I p) :
    mvfderiv I u p x = σ * slope I g t u p * g p (h.null.L p) x := by
  have H := h.outward p x
  rw [h.oriented_deriv,smul_apply,smul_eq_mul] at H
  linear_combination -σ * H - mvfderiv I u p x * h.sign_sq

omit [IsManifold I ∞ M] in
theorem level (c : ℝ) : {p | u p = c} = {p | oriented σ u p = -σ * c} :=
  Set.ext fun _ => (mul_right_inj' (neg_ne_zero.mpr h.sign_ne)).symm

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
    [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]
    [MeasurableSpace M] [BorelSpace M]

/-- The measure `n dt dA` of the level `u = c`, as a measure on the slab. -/
def face (c : ℝ) : Measure M := (h.null.nuL (-σ * c)).map Subtype.val

/-- The induced area of the section of the level `u = c` at time `r`. -/
def sectionArea (r c : ℝ) : Measure M := h.null.sectionMeasure r (-σ * c)

theorem lintegral_face [SecondCountableTopology M] (c : ℝ) {F : M → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂h.face c) =
      ∫⁻ r in J.carrier, ∫⁻ p, F p * ENNReal.ofReal (lapse I g t p) ∂h.sectionArea r c :=
  (lintegral_map hF measurable_subtype_coe).trans (h.null.nuL_ambient (-σ * c) hF)

/-- The face measure is carried by its level. -/
theorem face_level (c : ℝ) : ∀ᵐ p ∂h.face c, u p = c := by
  have hm : MeasurableSet {p | u p = c} :=
    (isClosed_eq (scalar_contMDiff h.smooth_u).continuous continuous_const).measurableSet
  refine (ae_map_iff measurable_subtype_coe.aemeasurable hm).mpr (Eventually.of_forall fun q => ?_)
  exact (h.level c).ge q.property

/-- Single times are null for the face measure. -/
theorem face_time [SecondCountableTopology M] (c r : ℝ) : h.face c {p | t p = r} = 0 := by
  have hm : MeasurableSet {p | t p = r} :=
    (isClosed_eq h.clock.continuous continuous_const).measurableSet
  exact (Measure.map_apply measurable_subtype_coe hm).trans (h.null.nuL_section _ r)

end SignedPhase

namespace NullSetting

variable {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

/-- The gradient of a scalar along the sections of the levels, in the ambient tangent space. -/
def angular (f : M → ℝ) (p : M) : TangentSpace I p :=
  sliceGradient I g t f p - g p (sliceGradient I g t f p) (h.N p) • h.N p

/-- The length of the gradient of a scalar along the sections of the levels. -/
def angularLength (f : M → ℝ) (p : M) : ℝ := √(g p (h.angular f p) (h.angular f p))

end NullSetting
end Curvature.Coarea
