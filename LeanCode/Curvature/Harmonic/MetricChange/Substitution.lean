import Curvature.Harmonic.MetricChange.Substitution.Envelope

/-!
# Integrated metric errors in changed coordinates

`st:fd019-3:metric-change`. The bound is uniform over the domain,
coordinate change, tensor and chart restriction. All intermediate
norms use restricted Euclidean volume. Only the original finite error
size needs conversion to a real number.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {L K C : ℝ} {Y : X → X} {g H : X → Mat 3} {U V : Set X}

/-- The determinant loss multiplies the three L² estimates. The
undifferentiated L∞ term is transferred just by surjectivity. -/
def integrationConstant (L K C : ℝ) : ℝ :=
  let J := Real.sqrt (6 * K^3)
  let W := C * (1 + derivativeFactor L K)
  C + (J * (ballPower L (1/2) * C) + J * W + J * W)

theorem integrationConstant_pos (_hL : 1 ≤ L) (hK : 1 ≤ K) (hC : 0 < C) :
    0 < integrationConstant L K C := by
  have := ballPower_nonneg L (1/2)
  have := derivativeFactor_nonneg L (zero_le_one.trans hK)
  unfold integrationConstant
  dsimp only
  positivity

private theorem combine (L : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (m : ℝ≥0∞) :
    let J := ENNReal.ofReal (Real.sqrt (6 * K^3))
    let W := ENNReal.ofReal C * (ENNReal.ofReal (1 + derivativeFactor L K) * m)
    ENNReal.ofReal C * m +
        (J * (ENNReal.ofReal (ballPower L (1/2)) * (ENNReal.ofReal C * m)) + J * W + J * W) =
      ENNReal.ofReal (integrationConstant L K C) * m := by
  have hv := ballPower_nonneg L (1/2)
  have hp := derivativeFactor_nonneg L hK
  unfold integrationConstant
  dsimp only
  conv_rhs =>
    rw [ENNReal.ofReal_add hC (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hv,
    ENNReal.ofReal_mul hC, add_mul, mul_assoc]

theorem integrate_bound (_hL : 1 ≤ L) (hK : 1 ≤ K) (hC : 0 < C)
    (h : Data U Y g K) (hU : U ⊆ ball 0 L) (χ : OpenPartialHomeomorph X X)
    (hD : χ.source ⊆ U) (hy : EqOn Y χ χ.source) (_hH : ContDiffOn ℝ ∞ H χ.target)
    (hm : errorSize U (error g Y) Y < ⊤)
    (hp : ∀ x ∈ χ.source,
      ‖H (Y x)‖ ≤ C * (errorSize U (error g Y) Y).toReal ∧
      ‖D₁ H (Y x)‖ + ‖D₂ H (Y x)‖ ≤ C * envelope Y (error g Y) (errorSize U (error g Y) Y).toReal x) :
    targetSize χ.target H ≤ ENNReal.ofReal (integrationConstant L K C) * errorSize U (error g Y) Y := by
  let m := errorSize U (error g Y) Y
  let W := envelope Y (error g Y) m.toReal
  let J := ENNReal.ofReal (Real.sqrt (6 * K^3))
  let Z := ENNReal.ofReal C * (ENNReal.ofReal (1 + derivativeFactor L K) * m)
  have hk := zero_le_one.trans hK
  have hc : ENNReal.ofReal (C * m.toReal) = ENNReal.ofReal C * m := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hm.ne]
  have htop : eLpNorm H ⊤ (volume.restrict χ.target) ≤ ENNReal.ofReal C * m := by
    rw [← hc,eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy'
    obtain ⟨x,hx,rfl⟩ := χ.surjOn hy'
    rw [← hy hx]
    exact (hp x hx).1
  have hsub {E : Type} [NormedAddCommGroup E] (f : X → E) :
      eLpNorm f 2 (volume.restrict χ.target) ≤ J * eLpNorm (fun x => f (Y x)) 2
        (volume.restrict χ.source) :=
    substitution hk hy ((h.smooth.differentiableOn (by simp)).mono hD)
      (fun x hx => h.forward x (hD hx)) f
  have h₀ : eLpNorm H 2 (volume.restrict χ.target) ≤
      J * (ENNReal.ofReal (ballPower L (1/2)) * (ENNReal.ofReal C * m)) := by
    rw [← hc]
    exact (hsub H).trans (mul_le_mul_right (constant_two (v := fun x => H (Y x)) (hD.trans hU)
      (fun x hx => (hp x hx).1) χ.open_source.measurableSet) _)
  have he : eLpNorm W 2 (volume.restrict χ.source) ≤
      ENNReal.ofReal (1 + derivativeFactor L K) * m :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hD)).trans (envelope_two hk h hU hm)
  have hd {E : Type} [NormedAddCommGroup E] (f : X → E)
      (hf : ∀ x ∈ χ.source, ‖f (Y x)‖ ≤ C * W x) :
      eLpNorm f 2 (volume.restrict χ.target) ≤ J * Z := by
    have hh : ∀ᵐ x ∂volume.restrict χ.source, ‖f (Y x)‖ ≤ C * ‖W x‖ := by
      filter_upwards [ae_restrict_mem χ.open_source.measurableSet] with x hx
      exact (hf x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)
    exact (hsub f).trans (mul_le_mul_right
      ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x => f (Y x)) hh 2).trans (mul_le_mul_right he _)) _)
  have h₁ := hd (D₁ H) fun x hx => (le_add_of_nonneg_right (norm_nonneg _)).trans (hp x hx).2
  have h₂ := hd (D₂ H) fun x hx => (le_add_of_nonneg_left (norm_nonneg _)).trans (hp x hx).2
  exact (add_le_add htop (add_le_add (add_le_add h₀ h₁) h₂)).trans_eq (combine L hk hC.le m)

/-- The numerical constant is chosen before all fields and domains. -/
theorem integrate (hL : 1 ≤ L) (hK : 1 ≤ K) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {U : Set X} {Y : X → X} {g H : X → Mat 3},
      Data U Y g K → U ⊆ ball 0 L → ∀ χ : OpenPartialHomeomorph X X,
      χ.source ⊆ U → EqOn Y χ χ.source → ContDiffOn ℝ ∞ H χ.target →
      errorSize U (error g Y) Y < ⊤ →
      (∀ x ∈ χ.source,
        ‖H (Y x)‖ ≤ C * (errorSize U (error g Y) Y).toReal ∧
        ‖D₁ H (Y x)‖ + ‖D₂ H (Y x)‖ ≤ C * envelope Y (error g Y) (errorSize U (error g Y) Y).toReal x) →
      targetSize χ.target H ≤ ENNReal.ofReal c * errorSize U (error g Y) Y :=
  ⟨_,integrationConstant_pos hL hK hC,fun h hU χ => integrate_bound hL hK hC h hU χ⟩

end Curvature.Harmonic.MetricChange
