import Curvature.Optical.Lapse.Trace.Power
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Transverse estimate for real and complex arrays

For `st:first-optical:connection-lapse:trace`, use the underlying
real inner product. The formulas include zero-dimensional targets
and require no division by the length of the section.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Lapse

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {Φ : ℝ × Y → X} {σ : ℝ → Measure X}
    {u : X → E} {D : X → ℝ} {K m q p : ℝ}

theorem array_trace (hΦ : Measurable Φ) (hK : 1 ≤ K)
    (hv : (volume.prod ν).map Φ ≤ ENNReal.ofReal (K^(3/2:ℝ)) • μ)
    (hs : ∀ t, σ t ≤ ENNReal.ofReal K • ν.map (fun y => Φ (t,y)))
    (hp : Real.HolderConjugate p q) (hm : 2 ≤ m)
    (hu : Measurable fun x => ‖u x‖)
    (hi : eLpNorm u (ENNReal.ofReal ((m-1)*q)) μ < ⊤)
    (hD : AEMeasurable D μ) (hc : ∀ y, ContDiff ℝ 1 (fun s => u (Φ (s,y))))
    (hd : ∀ s y, ‖deriv (fun t => u (Φ (t,y))) s‖ ≤ √K * D (Φ (s,y))) (v : ℝ) :
    (∫⁻ x, ‖u x‖ₑ ^ m ∂σ v) ≤
      ENNReal.ofReal m * ENNReal.ofReal K ^ 3 *
        eLpNorm u (ENNReal.ofReal ((m-1)*q)) μ ^ (m-1) * eLpNorm D (ENNReal.ofReal p) μ := by
  have H (y) : ∃ d : ℝ → ℝ, Continuous d ∧
      ∀ t, HasDerivAt (fun s => ‖u (Φ (s,y))‖^2) (d t) t ∧
        |d t| ≤ 2 * √K * ‖u (Φ (t,y))‖ * ‖D (Φ (t,y))‖ := by
    let f := fun s => u (Φ (s,y))
    have hg : ContDiff ℝ 1 f := hc y
    refine ⟨fun t => 2 * ⟪deriv f t,f t⟫,
      continuous_const.mul ((hg.continuous_deriv le_rfl).inner hg.continuous),?_⟩
    intro t
    have H := (hg.differentiable one_ne_zero t).hasDerivAt
    constructor
    · have he := H.inner ℝ H
      simp only [real_inner_self_eq_norm_sq,real_inner_comm (deriv f t) (f t),← two_mul] at he
      exact he
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hh := (abs_real_inner_le_norm (deriv f t) (f t)).trans
        (mul_le_mul_of_nonneg_right (hd t y) (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      calc
        _ = 2 * √K * ‖u (Φ (t,y))‖ * D (Φ (t,y)) := by unfold f; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have he := transverse hΦ hK hv hs hp hm hu (fun x => norm_nonneg _)
    (by rw [eLpNorm_norm]; exact hi) hD H v
  simpa only [eLpNorm_norm,enorm_norm] using he

end Curvature.Optical.Lapse
