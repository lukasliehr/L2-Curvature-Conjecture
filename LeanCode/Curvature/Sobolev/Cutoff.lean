import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The fixed radial cutoff and normalized mollifiers

These are the choices in `st:fourier:conventions` (6) and
`st:fourier:cutoff-choices`. The dilated kernels use the same normalized
function and carry a proof of their changed support radius.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped Distributions BoundedContinuousFunction ContDiff

namespace Curvature.Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def cutoff (x : V) : ℝ := Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)

theorem cutoff_smooth : ContDiff ℝ ∞ (cutoff : V → ℝ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)

section Radial
omit [InnerProductSpace ℝ V]

theorem cutoff_nonneg (x : V) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (x : V) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_one {x : V} (hx : ‖x‖ ≤ 1) : cutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg x]

theorem cutoff_zero {x : V} (hx : 2 ≤ ‖x‖) : cutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

theorem cutoff_tsupport : tsupport (cutoff : V → ℝ) ⊆ closedBall 0 2 := by
  refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
  intro x hx
  exact cutoff_zero (le_of_not_ge (by simpa [mem_closedBall] using hx))

end Radial

variable [FiniteDimensional ℝ V]

theorem cutoff_compact : HasCompactSupport (cutoff : V → ℝ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) cutoff_tsupport

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A compactly supported function always has a positive support radius. -/
theorem exists_support_radius {f : V → ℝ} (hf : HasCompactSupport f) :
    ∃ r : ℝ, 0 < r ∧ tsupport f ⊆ closedBall 0 r :=
  (show IsCompact (tsupport f) from hf).isBounded.subset_closedBall_lt 0 0

def cutoffTest (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : 𝓓((⊤ : TopologicalSpace.Opens V), ℝ) :=
  ⟨cutoff, cutoff_smooth, cutoff_compact, subset_univ _⟩

omit [FiniteDimensional ℝ V] in
/-- Uniform domination for an arbitrary compact smooth cutoff. -/
theorem cutoff_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens V), ℝ)) (f : V → E) (x : V) (R : ℝ) :
    ‖(1 - ψ (R⁻¹ • x)) • f x‖ ≤ (1 + ‖(ψ : V →ᵇ ℝ)‖) * ‖f x‖ := by
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  exact add_le_add_right ((ψ : V →ᵇ ℝ).norm_coe_le_norm _) _

omit [FiniteDimensional ℝ V] in
theorem cutoff_scaled_one {x : V} {R : ℝ} (hR : 0 < R) (hx : ‖x‖ ≤ R) :
    cutoff (R⁻¹ • x) = 1 := by
  apply cutoff_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR, mul_one]
  exact hx

variable [MeasurableSpace V] [BorelSpace V]

/-- A compact smooth nonnegative kernel of mass one, with a chosen radius. -/
structure Mollifier (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] where
  density : V → ℝ
  radius : ℝ
  pos : 0 < radius
  smooth : ContDiff ℝ ∞ density
  nonneg : 0 ≤ density
  mass : (∫ x, density x) = 1
  support : tsupport density ⊆ closedBall 0 radius

theorem Mollifier.compact (ρ : Mollifier V) : HasCompactSupport ρ.density :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ρ.support

theorem Mollifier.integrable (ρ : Mollifier V) : Integrable ρ.density :=
  ρ.smooth.continuous.integrable_of_hasCompactSupport ρ.compact

/-- The manuscript's choice obtained by normalizing `x ↦ χ(2x)`. -/
theorem exists_unit_mollifier :
    ∃ ρ : Mollifier V, ρ.radius = 1 ∧ ∀ x,
      ρ.density x = cutoff ((2 : ℝ) • x) / ∫ y : V, cutoff ((2 : ℝ) • y) := by
  let h := fun x : V ↦ cutoff ((2 : ℝ) • x)
  have hc : ContDiff ℝ ∞ h := cutoff_smooth.comp (contDiff_const.smul contDiff_id)
  have hs : tsupport h ⊆ closedBall 0 1 := by
    refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
    intro x hx
    have hx' : 1 < ‖x‖ := by simpa [mem_closedBall] using hx
    apply cutoff_zero
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hk : HasCompactSupport h :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have hp : 0 < ∫ y, h y := by
    apply hc.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hk
      (fun x ↦ cutoff_nonneg _) (x := 0)
    simp [h, cutoff_one]
  refine ⟨⟨fun x ↦ h x / ∫ y, h y, 1, one_pos, hc.div_const _,
    fun x ↦ div_nonneg (cutoff_nonneg _) hp.le, ?_, ?_⟩, rfl, fun _ ↦ rfl⟩
  · rw [integral_div, div_self hp.ne']
  · refine (closure_mono ?_).trans hs
    exact Function.support_subset_iff'.mpr fun x hx ↦ by
      rw [Function.notMem_support.mp hx, zero_div]

/-- Positive dilations keep unit mass and multiply the support radius by δ. -/
def Mollifier.dilate (ρ : Mollifier V) {δ : ℝ} (hδ : 0 < δ) : Mollifier V where
  density x := (δ ^ Module.finrank ℝ V)⁻¹ * ρ.density (δ⁻¹ • x)
  radius := δ * ρ.radius
  pos := mul_pos hδ ρ.pos
  smooth := contDiff_const.mul (ρ.smooth.comp (contDiff_const.smul contDiff_id))
  nonneg x := mul_nonneg (by positivity) (ρ.nonneg _)
  mass := by
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume ρ.density hδ.le,
      ρ.mass, smul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]
  support := by
    refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
    intro x hx
    have hout : δ⁻¹ • x ∉ tsupport ρ.density := by
      intro hx'
      have h := ρ.support hx'
      rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_le_iff₀ hδ] at h
      exact hx (by rwa [mem_closedBall, dist_zero_right])
    rw [image_eq_zero_of_notMem_tsupport hout, mul_zero]

/-- Convolution with the chosen mollifier at positive scale. Use this integral
only where the translated product is integrable. -/
def Mollifier.convolve (ρ : Mollifier V) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {δ : ℝ} (hδ : 0 < δ) (f : V → E) (x : V) : E :=
  ∫ y, (ρ.dilate hδ).density (x - y) • f y

end Curvature.Sobolev
