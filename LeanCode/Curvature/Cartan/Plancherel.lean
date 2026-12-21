import Curvature.Atoms.Radial
import Curvature.Measure.MaskBackground

/-!
# Radial Plancherel on the reference coefficient class

Part 18, Lemma 122.14 (`st:cartan-wave:plancherel`). Store the weighted
coefficient in ordinary Euclidean L². Its radial data are extended by
zero to the negative line. The pointwise slice assignment uses zero also
when the radial square integral diverges.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real
noncomputable section

namespace Curvature.Cartan.Plancherel
open Angular (Space Sphere σ)
open Atoms Atoms.Radial Fourier.ProductL2

/-- Input `z` is the class of ξ ↦ |ξ|² f(ξ). -/
def profile : Square →L[ℂ] Output :=
  transform.comp W.store.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem norm_profile (z : Square) : ‖profile z‖ = √(2 * π) * ‖z‖ := by
  change ‖transform (W.store.symm z)‖ = _
  rw [norm_transform,W.store.symm.norm_map]

/-- Every angular section is assigned its own transform before passing
to equivalence classes in angle. -/
def line (f : Space → ℂ) (w : Sphere) : Line := FourierScale.positive (slice volume (raw f) w)

variable {f : Space → ℂ} {w : Sphere}

theorem line_measurable (hf : Measurable f) : StronglyMeasurable (line f) := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure ℝ)) :=
    (Fourier.separable_square_classes volume ℝ).1
  exact FourierScale.positive.continuous.comp_stronglyMeasurable (measurable_slice (measurable_raw hf))

theorem line_zero (h : (∫⁻ r, ‖raw f (w,r)‖ₑ ^ 2) = ⊤) : line f w = 0 := by
  have hn : ¬ MemLp (fun r => raw f (w,r)) 2 volume := by
    intro hm
    rw [← slice_square volume (fun r => raw f (w,r))] at h
    exact (ENNReal.pow_lt_top hm.2).ne h
  rw [line, slice_zero hn, map_zero]

theorem line_integral (hi : Integrable (fun r => raw f (w,r)))
    (hm : MemLp (fun r => raw f (w,r)) 2 volume) :
    let F (v : ℝ) := ∫ r in Ioi (0 : ℝ),
      FourierScale.kernel r v * (r ^ 3 • f (r • (w : Space)))
    Continuous F ∧ ⇑(line f w) =ᵐ[volume] F := by
  intro F
  have he : F = FourierScale.ordinary (fun r => raw f (w,r)) := by
    funext v
    unfold F FourierScale.ordinary
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : 0 < r <;> simp [raw,indicator,hr]
  rw [he,line,slice_eq hm]
  exact (FourierScale.integral_rep hi hm).2

theorem line_ae {z : Square} (hf : Measurable f) (hz : ⇑z =ᵐ[volume] W.weight f) :
    ∀ᵐ w ∂σ, MemLp (fun r => raw f (w,r)) 2 volume ∧
      J (profile z) w = line f w ∧
      (fun v => profile z (w,v)) =ᵐ[volume] (line f w) :=
  slices hf (((W.store.symm z).rep_iff _).mpr hz)

/-- Pair with the constant one on the sphere of mass `4π`. -/
theorem angle_le (z : Square) :
    (∫⁻ w, ‖J (profile z) w‖ₑ ∂σ) ≤ ENNReal.ofReal (2 * √2 * π) * ‖z‖ₑ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (Lp.memLp (J (profile z))).1
  rw [eLpNorm_one_eq_lintegral_enorm, ← Lp.enorm_def, ← ofReal_norm,
    J.norm_map, norm_profile, Angular.sphere_mass_ennreal, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    show (1 / 1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.sqrt_eq_rpow] at h
  have hc : √(2 * π) * √(4 * π) = 2 * √2 * π := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    calc
      _ = 2 * √2 * (√π ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt Real.pi_pos.le]
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm, hc,
    ENNReal.ofReal_mul (by positivity), ofReal_norm]

theorem angular (hf : Measurable f) (hm : MemLp (W.weight f) 2 volume) :
    MemLp (line f) 2 σ ∧ Integrable (line f) σ ∧
    (∫ w, ‖line f w‖ ∂σ) ≤ 2 * √2 * π * lpNorm (W.weight f) 2 volume := by
  let z := hm.toLp (W.weight f)
  have he : (line f) =ᵐ[σ] ⇑(J (profile z)) :=
    (line_ae hf hm.coeFn_toLp).mono fun _ h => h.2.1.symm
  have hl := (Lp.memLp (J (profile z))).ae_eq he.symm
  have hi := hl.integrable (by norm_num)
  refine ⟨hl,hi,?_⟩
  have hn : ‖z‖ = lpNorm (W.weight f) 2 volume := by
    rw [← toReal_eLpNorm hm.1]
    exact Lp.norm_toLp _ hm
  rw [← hn]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  have he' : (fun w => ‖line f w‖ₑ) =ᵐ[σ] fun w => ‖J (profile z) w‖ₑ := he.fun_comp enorm
  rw [ofReal_integral_norm_eq_lintegral_enorm hi, lintegral_congr_ae he',
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * √2 * π), ofReal_norm]
  exact angle_le z

/-- Norm, joint representative and angular integrability for the very
same weighted coefficient. -/
theorem radial_plancherel (hf : Measurable f) (hm : MemLp (W.weight f) 2 volume) :
    let z := hm.toLp (W.weight f)
    ‖profile z‖ = √(2 * π) * lpNorm (W.weight f) 2 volume ∧
    StronglyMeasurable (line f) ∧
    (∀ᵐ w ∂σ, J (profile z) w = line f w ∧
      (fun v => profile z (w,v)) =ᵐ[volume] (line f w)) ∧
    Integrable (line f) σ ∧ (∫ w, ‖line f w‖ ∂σ) ≤ 2 * √2 * π * lpNorm (W.weight f) 2 volume := by
  intro z
  refine ⟨?_, line_measurable hf, (line_ae hf hm.coeFn_toLp).mono fun _ h => h.2,
    (angular hf hm).2⟩
  rw [norm_profile,← toReal_eLpNorm hm.1]
  exact congrArg (√(2 * π) * ·) (Lp.norm_toLp _ hm)

end Curvature.Cartan.Plancherel
