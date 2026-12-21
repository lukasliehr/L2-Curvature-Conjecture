import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise, compact and integral bounds

Lemma 127.11 (`st:xb-190:continuous-bounds`). Open positivity is the
only property of Lebesgue measure used for the pointwise estimate.
The integral estimates apply in particular to real Euclidean arrays,
including arrays of length zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Terminal.ContinuousBounds

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {U K : Set X} {f : X → E} {A : ℝ}

theorem pointwise [TopologicalSpace X] [μ.IsOpenPosMeasure]
    (ho : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ᵐ x ∂μ.restrict U, ‖f x‖ ≤ A) {x : X} (hx : x ∈ U) :
    ‖f x‖ ≤ A := by
  have he : (fun y => max ‖f y‖ A) =ᵐ[μ.restrict U] fun _ => A :=
    h.mono fun _ hy => max_eq_right hy
  exact max_eq_right_iff.mp
    (Measure.eqOn_open_of_ae_eq he ho (hf.norm.sup continuousOn_const) continuousOn_const hx)

theorem integral (hu : μ U < ⊤) (hf : AEStronglyMeasurable f (μ.restrict U))
    (h : ∀ᵐ x ∂μ.restrict U, ‖f x‖ ≤ A) :
    (∫⁻ x in U, ‖f x‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal (A^2) * μ U ∧
    ENNReal.ofReal (A^2) * μ U < ⊤ ∧
    IntegrableOn (fun x => ‖f x‖^2) U μ ∧
    (∫ x in U, ‖f x‖^2 ∂μ) ≤ A^2 * μ.real U := by
  have hh : ∀ᵐ x ∂μ.restrict U, ‖f x‖^2 ≤ A^2 :=
    h.mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx _
  have hc : IntegrableOn (fun _ => A^2) U μ := integrableOn_const hu.ne
  have hi : IntegrableOn (fun x => ‖f x‖^2) U μ := by
    refine hc.mono' (hf.norm.pow 2) ?_
    filter_upwards [hh] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨?_,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu,hi,?_⟩
  · rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [hh] with x hx
    simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  · exact (integral_mono_ae hi hc hh).trans_eq (by rw [setIntegral_const,smul_eq_mul,mul_comm])

theorem compact [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {w : X → ℝ}
    (hk : IsCompact K) (hf : ContinuousOn f K) (hw : ContinuousOn w K)
    (hn : ∀ x ∈ K, 0 ≤ w x) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ x ∈ K, ‖f x‖ ≤ A ∧ w x ≤ B) ∧
      ENNReal.ofReal (A^2 * B) * μ K < ⊤ ∧
      ∀ U ⊆ K, MeasurableSet U →
        (∫⁻ x in U, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (w x) ∂μ) ≤
          ENNReal.ofReal (A^2 * B) * μ K := by
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hf
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hw
  have h (x) (hx : x ∈ K) : ‖f x‖ ≤ max a 0 ∧ w x ≤ max b 0 :=
    ⟨(ha x hx).trans (le_max_left _ _),
      (Real.le_norm_self _).trans ((hb x hx).trans (le_max_left _ _))⟩
  refine ⟨max a 0,max b 0,le_max_right _ _,le_max_right _ _,h,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top,?_⟩
  intro U hu hU
  refine (le_trans ?_ (mul_le_mul_right (measure_mono hu) _))
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hU] with x hx
  obtain ⟨hx₁,hx₂⟩ := h x (hu hx)
  have he := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx₁ 2) hx₂
    (hn _ (hu hx)) (sq_nonneg _)
  simpa only [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    using ENNReal.ofReal_le_ofReal he

end Curvature.Terminal.ContinuousBounds
