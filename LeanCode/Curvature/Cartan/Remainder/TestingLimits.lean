import Curvature.Cartan.Remainder.CutLaplacian
import Curvature.Cartan.Remainder.Testing
import Curvature.LeafInverse.Chart

/-!
# The limits in the tested Poisson equation

For `st:round5-TE:weak-endpoint`. The cutoffs `χ_m` have the radii `m+1` in a global chart with
comparable metric. The terms with `dχ_m` or `Δχ_m` in the tested identity tend to zero for
`w ∈ L²`, `dv ∈ L²`, bounded `v` and `F ∈ L^{3/2}`. The other terms converge by dominated
convergence. The limit is `∫ sw = ∫ ⟨dv,F⟩ - ∫ vG`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Elliptic.ReferenceLapse (Background.L₁ Background.cutoff_bounds)
open Green (Covector SmoothCovector Source covectorLength inverse pair sharp)
open Harmonic (X laplacian volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound covector)
open LeafInverse (pair_abs_le)
open MetricWeights (Comparable)
open ReferenceLapse (cutoff cutoff_compact cutoff_deriv cutoff_error cutoff_limit cutoff_range
  cutoff_smooth integral_mul_le)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

/-- The exponents of the splitting `|F| = |F|^(1/4) |F|^(3/4)` and of the pairing. -/
theorem exponents : (3/2:ℝ≥0∞) / (1/4) = 6 ∧ (3/2:ℝ≥0∞) / (3/4) = 2 ∧
    (3:ℝ≥0∞)⁻¹ + (3/2)⁻¹ = 1 := by
  refine ⟨((ENNReal.eq_div_iff (by norm_num) (by finiteness)).mpr ?_).symm,
    ((ENNReal.eq_div_iff (by norm_num) (by finiteness)).mpr ?_).symm,?_⟩
  · refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    norm_num
  · refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    norm_num
  · have h : (3/2:ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨by finiteness,h⟩)
      (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) h]
    norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
  (c : Diffeomorph I I M X ∞) {g : BilinearField I M} (hg : IsRiemannian I g) {Λ : ℝ}
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {v w : M → ℝ} {q F : Covector M}

local notation "ν" => volumeMeasure hg

/-- The cutoffs may be removed from the integral of an integrable function. -/
theorem cut_tendsto {f : M → ℝ} (hf : Integrable f ν) :
    Tendsto (fun m : ℕ => ∫ x, cutoff c (m+1) x * f x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun m => ?_) hf.norm
    (fun m => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · exact (cutoff_smooth c _).continuous.aestronglyMeasurable.mul hf.1
  · rw [norm_mul,Real.norm_of_nonneg (cutoff_range c _ x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range c _ x).2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_limit c x] with m hm
    rw [hm,one_mul]

/-- `∫ w ⟨dv,dχ_m⟩ → 0`. -/
theorem slope_tendsto (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ)
    (hw : MemLp w 2 ν) (hq : MemLp (covectorLength g q) 2 ν) :
    Tendsto (fun m : ℕ => ∫ x, w x * pair g q (mvfderiv I (cutoff c (m+1))) x ∂ν) atTop
      (𝓝 0) := by
  let L := √Λ * Background.L₁
  have hi : Integrable (fun x => |w x| * covectorLength g q x) ν :=
    (integral_mul_le (ENNReal.inv_two_add_inv_two) hw.abs hq (fun _ => abs_nonneg _)
      fun _ => Real.sqrt_nonneg _).1
  refine squeeze_zero_norm (a := fun m : ℕ => L / (m+1) * ∫ x, |w x| * covectorLength g q x ∂ν)
    (fun m => ?_) ?_
  · refine (norm_integral_le_of_norm_le (hi.const_mul (L/(m+1))) (.of_forall fun x => ?_)).trans_eq
      (integral_const_mul _ _)
    have h₁ := pair_abs_le hg q (mvfderiv I (cutoff c (m+1:ℝ))) x
    rw [Green.LapseEnergy.energy_length hg] at h₁
    have h₂ := cutoff_deriv c hg hΛ hc (by positivity : (0:ℝ) < m+1) x
    have h₃ : 0 ≤ covectorLength g q x := Real.sqrt_nonneg _
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ |w x| * (covectorLength g q x * (L/(m+1))) :=
        mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ h₃)) (abs_nonneg _)
      _ = _ := by ring
  · have ht : Tendsto (fun m : ℕ => L / (m+1:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [zero_mul] using ht.mul_const (∫ x, |w x| * covectorLength g q x ∂ν)

/-- `∫ v dχ_m(F♯) → 0` for bounded `v` and `F ∈ L^{3/2}`. -/
theorem flux_tendsto (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ) {K : ℝ}
    (hK : 0 ≤ K) (hv : ∀ᵐ x ∂ν, |v x| ≤ K) (hF : MemLp (covectorLength g F) (3/2) ν) :
    Tendsto (fun m : ℕ => ∫ x, v x * mvfderiv I (cutoff c (m+1)) x (sharp g F x) ∂ν) atTop
      (𝓝 0) := by
  have h₁ := hF.norm_rpow_div (1/4)
  have h₂ := hF.norm_rpow_div (3/4)
  rw [exponents.1] at h₁
  rw [exponents.2.1] at h₂
  obtain ⟨hi,ht⟩ := cutoff_error hg c hΛ hc h₁ h₂
  refine squeeze_zero_norm (fun m => ?_) (by simpa only [mul_zero] using ht.const_mul K)
  refine (norm_integral_le_of_norm_le ((hi m).const_mul K) ?_).trans_eq (integral_const_mul _ _)
  filter_upwards [hv] with x hx
  have h₃ : 0 ≤ covectorLength g F x := Real.sqrt_nonneg _
  have h₄ : |‖covectorLength g F x‖ ^ (1/4:ℝ≥0∞).toReal| *
      |‖covectorLength g F x‖ ^ (3/4:ℝ≥0∞).toReal| = covectorLength g F x := by
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),Real.norm_of_nonneg h₃,
      ← Real.rpow_add_of_nonneg h₃ (by positivity) (by positivity)]
    norm_num
  have h₅ := pair_abs_le hg (mvfderiv I (cutoff c (m+1:ℝ))) F x
  rw [Green.LapseEnergy.energy_length hg] at h₅
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mul_le_mul hx h₅ (abs_nonneg _) hK).trans_eq ?_
  rw [mul_right_comm |_|,h₄]
  ring

/-- `∫ v w Δχ_m → 0` for bounded `v`. -/
theorem laplacian_tendsto (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ)
    (hD : MemLp (fun y => ‖fderiv ℝ (coordinateForm g c) y‖) 2 volume) {K : ℝ}
    (hv : ∀ᵐ x ∂ν, |v x| ≤ K) (hw : MemLp w 2 ν) :
    Tendsto (fun m : ℕ => ∫ x, v x * (w x * laplacian hg (cutoff c (m+1)) x) ∂ν) atTop
      (𝓝 0) := by
  have hb (m : ℕ) : ‖∫ x, v x * (w x * laplacian hg (cutoff c (m+1)) x) ∂ν‖ₑ ≤
      ENNReal.ofReal K * eLpNorm w 2 ν * eLpNorm (laplacian hg (cutoff c (m+1))) 2 ν := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm,mul_assoc]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := w • laplacian hg (cutoff c (m+1))) (hv.mono
      fun x hx => ?_) 1).trans (mul_le_mul_right ?_ _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · exact eLpNorm_smul_le_mul_eLpNorm
        (laplacian_continuous hg (cutoff_smooth c _)).aestronglyMeasurable hw.1
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal K * eLpNorm w 2 ν *
      eLpNorm (laplacian hg (cutoff c (m+1))) 2 ν) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (cutoff_laplacian_tendsto c hg hΛ hc hD)
      (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.2.ne))
  have h₀ := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb
  have h₁ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₀
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Function.comp_def,toReal_enorm,ENNReal.toReal_zero] using h₁

variable [T2Space M] {hg} {S : ℝ} (h : SobolevBound hg S) (s : Source hg)

set_option quotPrecheck false in
local notation "U" => (inverse h s).value
set_option quotPrecheck false in
local notation "dU" => covector (inverse h s)

include c in
/-- The pairing with a smooth covector field is measurable. -/
theorem pair_measurable (hF : SmoothCovector F) : AEStronglyMeasurable (pair g dU F) ν := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (m : ℕ) x => cutoff c (m+1) x * pair g dU F x) (fun m => ?_) (.of_forall fun x => ?_)
  · have hi := (Green.Energy.parts h (inverse h s) (compact_smul (cutoff_smooth c (m+1:ℝ))
      (cutoff_compact c (by positivity)) hF)).1
    exact hi.1.congr (.of_forall (pair_smul g dU F _))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoff_limit c x] with m hm
    rw [hm,one_mul]

/-- **The Poisson equation paired with the Green inverse**, `∫ sw = ∫ ⟨dv,F⟩ - ∫ vG`. -/
theorem poisson_paired (hΛ : 1 ≤ Λ) (hc : Comparable (GlobalChart.metric g c) Λ)
    (hD : MemLp (fun y => ‖fderiv ℝ (coordinateForm g c) y‖) 2 volume) {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ᵐ x ∂ν, |U x| ≤ K) (hs : MemLp s 2 ν) (hq : MemLp (covectorLength g dU) 3 ν)
    (hw : ContMDiff I ℝ₀ ∞ w) (hF : SmoothCovector F) {G : M → ℝ} (hG : Continuous G)
    (he : ∀ x, laplacian hg w x = Green.delta hg F x + G x) (w₂ : MemLp w 2 ν)
    (F₂ : MemLp (covectorLength g F) (3/2) ν) (G₁ : MemLp G 1 ν) :
    (∫ x, s x * w x ∂ν) = (∫ x, pair g dU F x ∂ν) - ∫ x, U x * G x ∂ν := by
  have i₁ : Integrable (fun x => s x * w x) ν := hs.integrable_mul w₂
  have i₂ : Integrable (pair g dU F) ν :=
    (integral_mul_le exponents.2.2 hq F₂ (fun _ => Real.sqrt_nonneg _)
      fun _ => Real.sqrt_nonneg _).1.mono' (pair_measurable c h s hF)
        (.of_forall fun x => pair_abs_le hg _ _ x)
  have i₃ : Integrable (fun x => U x * G x) ν := by
    refine ((memLp_one_iff_integrable.mp G₁).norm.const_mul K).mono'
      ((Lp.aestronglyMeasurable U).mul G₁.1) (hv.mono fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have l₁ := cut_tendsto c hg i₁
  have l₂ := cut_tendsto c hg i₂
  have l₃ := cut_tendsto c hg i₃
  have l₄ := slope_tendsto c hg hΛ hc w₂ (Green.Energy.differential_mem (inverse h s))
  have l₅ := flux_tendsto c hg hΛ hc hK hv F₂
  have l₆ := laplacian_tendsto c hg hΛ hc hD hv w₂
  have hr := (l₂.sub l₃).add (((l₄.const_mul 2).add l₅).add l₆)
  rw [mul_zero,add_zero,add_zero,add_zero] at hr
  refine tendsto_nhds_unique (l₁.congr fun m => ?_) hr
  have hi := poisson_tested h s (cutoff_smooth c (m+1:ℝ)) (cutoff_compact c (by positivity)) hw hF
    hG he
  have a₁ : (∫ x, cutoff c (m+1) x * (s x * w x) ∂ν) =
      ∫ x, s x * (cutoff c (m+1) x * w x) ∂ν := integral_congr_ae (.of_forall fun x => by
    change cutoff c (m+1) x * (s x * w x) = s x * (cutoff c (m+1) x * w x)
    ring)
  have a₂ : (∫ x, cutoff c (m+1) x * (U x * G x) ∂ν) =
      ∫ x, U x * (cutoff c (m+1) x * G x) ∂ν := integral_congr_ae (.of_forall fun x => by
    change cutoff c (m+1) x * (U x * G x) = U x * (cutoff c (m+1) x * G x)
    ring)
  rw [a₁,a₂]
  exact hi

end Curvature.Cartan.Remainder
