import Curvature.Initial.RowRadial.Basic

/-!
# The reciprocal multiplier and exceptional-set convention

The inputs are taken with their zero-off-band representatives.
The multiplier r⁻¹ cancels exactly one of the two radial powers.
The representative is Borel in both variables, and continuous
and bounded on the entire phase line for each direction.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowRadial
open Angular (Sphere Space σ)
open DiagonalCaps (Geometry Caps Side)
open StructuredSymbol (Pair)
open Inversion (Seed)
open CompactPair (Coefficient Admissible wave frequencies)
open Coarea.Polar (radial)
open Differentiate (unit normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open RadialPlancherel (input weighted φ mass energy extension)
open Atoms.FourierScale (kernel)

theorem measurable_multiplier : Measurable multiplier :=
  (Complex.measurable_ofReal.comp measurable_subtype_coe).inv

variable {A : Caps} (D : Side A) (f : D.inputs)

theorem quotient_measurable : Measurable (quotient D f) :=
  (D.rep_measurable f).div (Complex.measurable_ofReal.comp measurable_norm)

theorem quotient_zero {ξ : Space} (hξ : ξ ∉ D.spectral) : quotient D f ξ = 0 := by
  rw [quotient,D.rep_off f hξ,zero_div]

theorem quotient_integrable : Integrable (quotient D f) volume := by
  have hc : 0 < A.Λ / A.C₀ := div_pos A.Λ_pos A.C₀_pos
  refine ((D.rep_integrable f).norm.div_const (A.Λ/A.C₀)).mono'
    (quotient_measurable D f).aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [quotient,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hξ : ξ ∈ D.spectral
  · exact div_le_div_of_nonneg_left (norm_nonneg _) hc (D.norm_bounds hξ).1
  simp [D.rep_off f hξ]

theorem input_eq : input multiplier (D.rep f) = quotient D f := by
  funext ξ
  by_cases hξ : ξ = 0
  · rw [hξ,(RadialPlancherel.origin measurable_multiplier _).1,quotient,D.rep_zero]
    simp
  have h := (extension measurable_multiplier).2.1 ⟨‖ξ‖,norm_pos_iff.mpr hξ⟩
  rw [input,h,quotient,div_eq_inv_mul]
  rfl

theorem weighted_eq : weighted multiplier (D.rep f) = D.rep f := by
  funext ξ
  by_cases hξ : ξ = 0
  · rw [hξ,(RadialPlancherel.origin measurable_multiplier _).2,D.rep_zero]
  have he : (‖ξ‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  rw [weighted,input_eq,quotient,Complex.real_smul,mul_div_cancel₀ _ he]

theorem data : RadialPlancherel.Data multiplier (D.rep f) := by
  refine ⟨measurable_multiplier,D.rep_measurable f,?_,?_⟩
  · rw [input_eq]
    exact quotient_integrable D f
  rw [weighted_eq]
  exact (Lp.memLp f.val).ae_eq (D.rep_ae f).symm

theorem exceptional_null : MeasurableSet (exceptional D f) ∧ σ (exceptional D f) = 0 :=
  (data D f).exceptional

theorem good : ∀ᵐ w ∂σ, w ∉ exceptional D f := (data D f).good

theorem slice_eq (w : Sphere) {r : ℝ} (hr : 0 < r) :
    φ multiplier (D.rep f) w r = (r:ℂ) * D.rep f (r • w.val) := by
  have h := RadialPlancherel.φ_value measurable_multiplier (D.rep f) w ⟨r,hr⟩
  change _ = (r:ℂ)⁻¹ * _ * (r:ℂ)^2 at h
  rw [h]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

theorem profile_apply {w : Sphere} (hw : w ∉ exceptional D f) (s : ℝ) :
    profile D f w s = ∫ r, kernel r s * ((r:ℂ) * D.rep f (r • w.val)) ∂radial := by
  rw [profile,RadialPlancherel.profile_apply hw]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  rw [slice_eq D f w hr]

theorem profile_zero {w : Sphere} (hw : w ∈ exceptional D f) (s : ℝ) :
    profile D f w s = 0 := RadialPlancherel.profile_zero hw s

theorem profile_measurable :
    Measurable (fun z : ℝ × Sphere => profile D f z.2 z.1) := (data D f).measurable

theorem profile_continuous (w : Sphere) : Continuous (profile D f w) := (data D f).continuous w

theorem profile_bounded (w : Sphere) : ∃ K : ℝ, ∀ s, ‖profile D f w s‖ ≤ K :=
  ⟨_,RadialPlancherel.profile_bound multiplier (D.rep f) w⟩

theorem profile_mem (w : Sphere) : MemLp (profile D f w) 2 volume := (data D f).profile_mem w

theorem b_nonneg (w : Sphere) : 0 ≤ b D f w :=
  indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _

theorem b_measurable : Measurable (b D f) :=
  ((data D f).energy_measurable.ennreal_toReal.sqrt).indicator (exceptional_null D f).1.compl

theorem b_zero {w : Sphere} (hw : w ∈ exceptional D f) : b D f w = 0 :=
  indicator_of_notMem (notMem_compl_iff.mpr hw) _

theorem b_sq {w : Sphere} (hw : w ∉ exceptional D f) :
    ENNReal.ofReal (b D f w)^2 = energy multiplier (D.rep f) w := by
  rw [b,indicator_of_mem (mem_compl hw),← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (not_or.mp hw).2]

theorem profile_norm (w : Sphere) :
    eLpNorm (profile D f w) 2 volume = ENNReal.ofReal (√(2*π)*b D f w) := by
  by_cases hw : w ∈ exceptional D f
  · rw [show profile D f w = 0 from funext (profile_zero D f hw),b_zero D f hw]
    simp
  apply (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).injective
  change eLpNorm (profile D f w) 2 volume ^ 2 = ENNReal.ofReal (√(2*π)*b D f w) ^ 2
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),b_sq D f hw]
  exact (show eLpNorm (profile D f w) 2 volume ^ 2 =
    ∫⁻ s, ‖profile D f w s‖ₑ ^ 2 by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (f := profile D f w)
        (μ := volume) (p := 2) two_ne_zero).trans ((data D f).energy_profile hw)

end Curvature.Initial.RowRadial
