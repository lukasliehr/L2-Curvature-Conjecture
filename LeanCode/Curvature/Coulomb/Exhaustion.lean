import Curvature.Coulomb.Setting
import Curvature.Geometry.ComparableCoordinates
import Curvature.Measure.CoordinateDensity
import Curvature.Optical.Estimates.Cutoff

/-!
# Exhaustion from global coordinates

Lemma `st:a15-coulomb:exhaustion`. For a metric on `ℝ³` comparable to the Euclidean one
with constant `Λ`, the comparison of norms in the global chart gives completeness, the
Sobolev bound with `(4/√3) Λ^{3/2}` and the cutoffs `χ(x/R)` on the balls of radius `R/2`.
The dilation has Jacobian `R³`, which cancels the cube of the factor `R⁻¹` in the
gradient, so the third power norm does not depend on `R`.
-/

open Filter MeasureTheory Metric Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Sobolev (classicalGradient S₃)

local notation "I" => 𝓘(ℝ, X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Norms of a dilated function on `ℝ³`, for every exponent. -/
theorem eLpNorm_dilate {G : Type*} [NormedAddCommGroup G] (F : X → G) {c : ℝ} (hc : 0 < c)
    (p : ℝ≥0∞) : eLpNorm (fun x => F (c • x)) p volume =
      ENNReal.ofReal ((c ^ 3)⁻¹) ^ (1 / p).toReal * eLpNorm F p volume := by
  have hm : MeasurableEmbedding (fun x : X => c • x) :=
    (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding
  have h := hm.eLpNorm_map_measure (g := F) (p := p) (μ := volume)
  rw [Measure.map_addHaar_smul volume hc.ne',finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hc 3)),eLpNorm_smul_measure_of_ne_zero
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hc 3))).ne'] at h
  exact h.symm

theorem gradient_dilate {χ : X → ℝ} (hχ : Differentiable ℝ χ) (R : ℝ) (x : X) :
    classicalGradient (fun y => χ (R⁻¹ • y)) x = R⁻¹ • classicalGradient χ (R⁻¹ • x) := by
  ext j
  change fderiv ℝ (fun y => χ (R⁻¹ • y)) x _ = R⁻¹ • fderiv ℝ χ (R⁻¹ • x) _
  rw [Optical.fderiv_dilate hχ]
  rfl

theorem gradient_dilate_norm {χ : X → ℝ} (hχ : Differentiable ℝ χ) {R : ℝ} (hR : 0 < R) :
    eLpNorm (classicalGradient fun y => χ (R⁻¹ • y)) ⊤ volume =
        ENNReal.ofReal R⁻¹ * eLpNorm (classicalGradient χ) ⊤ volume ∧
      eLpNorm (classicalGradient fun y => χ (R⁻¹ • y)) 3 volume =
        eLpNorm (classicalGradient χ) 3 volume := by
  have he : (classicalGradient fun y => χ (R⁻¹ • y)) =
      R⁻¹ • fun x => classicalGradient χ (R⁻¹ • x) := funext (gradient_dilate hχ R)
  have hi := inv_pos.mpr hR
  constructor
  · rw [he,eLpNorm_const_smul,eLpNorm_dilate _ hi,Real.enorm_of_nonneg hi.le]
    simp
  · rw [he,eLpNorm_const_smul,eLpNorm_dilate _ hi,Real.enorm_of_nonneg hi.le,← mul_assoc]
    have h : ENNReal.ofReal R⁻¹ * ENNReal.ofReal ((R⁻¹ ^ 3)⁻¹) ^ (1 / (3:ℝ≥0∞)).toReal = 1 := by
      have h3 : (1 / (3:ℝ≥0∞)).toReal = 1/3 := by simp
      rw [h3,ENNReal.ofReal_rpow_of_pos (by positivity),← ENNReal.ofReal_mul hi.le,
        inv_pow,inv_inv,← Real.rpow_natCast,← Real.rpow_mul hR.le]
      norm_num [hR.ne']
    rw [h,one_mul]

variable {g : BilinearField I X} (hg : IsRiemannian I g) {Λ : ℝ}

/-- The identity as a global chart. -/
def chart : Diffeomorph (𝓡 3) I X X ∞ := Diffeomorph.refl I X ∞

theorem comparable_chart (h : MetricWeights.Comparable g Λ) :
    CoordinateDensity.Comparable (CoordinateDensity.pullback g chart) Λ := by
  intro y v
  have hd : mfderiv (𝓡 3) I chart y = ContinuousLinearMap.id ℝ X := mfderiv_id
  rw [CoordinateDensity.pullback_apply,hd]
  exact h y v

section Norms

variable (hΛ : 1 ≤ Λ) (h : MetricWeights.Comparable g Λ)
include hΛ h

theorem differential_norm {f : X → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (p : ℝ≥0∞) :
    eLpNorm (length hg (differential f)) p (volumeMeasure hg) ≤
      ENNReal.ofReal (Λ ^ (1/2 + (3:ℕ) / (2 * p.toReal) : ℝ)) *
        eLpNorm (classicalGradient f) p volume := by
  rw [length_differential]
  exact CoordinateDensity.differential_eLpNorm_le hg chart b₃ hΛ (comparable_chart h) hf p

/-- Hypothesis (S) with the explicit constant. -/
theorem sobolev : IsSobolev hg (4 / √3 * Λ ^ (3/2:ℝ)) := by
  have hp := zero_lt_one.trans_le hΛ
  refine (isSobolev_iff hg (by positivity)).mpr fun v => ?_
  have h₁ := CoordinateDensity.eLpNorm_le hg chart b₃ hΛ (comparable_chart h) v.val 6
  have h₂ := Sobolev.sobolev_three_smooth ((Tests.smooth v).contDiff.of_le (by simp))
    (Tests.compact v)
  have h₃ := CoordinateDensity.gradient_eLpNorm_le hg chart b₃ hΛ (comparable_chart h)
    ((Tests.smooth v).mdifferentiable (by simp)) 2
  rw [← length_differential hg] at h₃
  refine h₁.trans ((mul_le_mul_right (h₂.trans (mul_le_mul_right h₃ _)) _).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by have := Sobolev.S₃_pos; positivity)]
  congr 2
  rw [mul_right_comm,← Real.rpow_add hp,mul_comm]
  norm_num [Sobolev.S₃]

variable {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hr : ∀ x, χ x ∈ Icc (0:ℝ) 1) (h₁ : ∀ x ∈ ball (0:X) 1, χ x = 1) {C : ℝ}

include hχ in
theorem dilated_norm (R : ℝ) (p : ℝ≥0∞) :
    eLpNorm (length hg (differential fun x => χ (R⁻¹ • x))) p (volumeMeasure hg) ≤
      ENNReal.ofReal (Λ ^ (1/2 + (3:ℕ) / (2 * p.toReal) : ℝ)) *
        eLpNorm (classicalGradient fun x => χ (R⁻¹ • x)) p volume :=
  differential_norm hg hΛ h
    (((hχ.comp (contDiff_const_smul R⁻¹)).contMDiff (n := ∞)).mdifferentiable (by simp)) p

/-- Hypothesis (E) for the balls and the dilated cutoffs. -/
def dilations (ha : Λ ^ (1/2:ℝ) * (eLpNorm (classicalGradient χ) ⊤ volume).toReal ≤ C)
    (hb : Λ * (eLpNorm (classicalGradient χ) 3 volume).toReal ≤ C)
    (hf : ∀ p, eLpNorm (classicalGradient χ) p volume ≠ ⊤) : Exhaustion hg C where
  K R := closedBall 0 (R/2)
  χ R x := χ (R⁻¹ • x)
  compact R _ := isCompact_closedBall 0 _
  nested R S _ hS := closedBall_subset_closedBall (by linarith)
  cover := eq_univ_of_forall fun x => mem_iUnion₂.mpr ⟨max 1 (2 * ‖x‖),mem_Ici.mpr (le_max_left _ _),by
    rw [mem_closedBall_zero_iff]
    linarith [le_max_right 1 (2 * ‖x‖)]⟩
  smooth R hR := ⟨(hχ.comp (contDiff_const_smul R⁻¹)).contMDiff,
    hc.comp_smul (inv_ne_zero (zero_lt_one.trans_le hR).ne')⟩
  range R _ x := hr _
  one R hR x hx := by
    have hp := zero_lt_one.trans_le hR
    refine h₁ _ ?_
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_lt_iff₀ hp,mul_one]
    linarith [mem_closedBall_zero_iff.mp hx]
  sup R hR := by
    have hp := zero_lt_one.trans_le hR
    refine (dilated_norm hg hΛ h hχ R ⊤).trans ?_
    rw [(gradient_dilate_norm (hχ.differentiable (by simp)) hp).1,← ENNReal.ofReal_toReal (hf ⊤),
      ← ENNReal.ofReal_mul (inv_pos.mpr hp).le,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_top,mul_zero,div_zero,add_zero,mul_left_comm,div_eq_inv_mul C R]
    exact mul_le_mul_of_nonneg_left ha (inv_pos.mpr hp).le
  three R hR := by
    have hp := zero_lt_one.trans_le hR
    refine (dilated_norm hg hΛ h hχ R 3).trans ?_
    rw [(gradient_dilate_norm (hχ.differentiable (by simp)) hp).2,← ENNReal.ofReal_toReal (hf 3),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_ofNat,show (1/2 + (3:ℕ) / (2 * 3) : ℝ) = 1 by norm_num,Real.rpow_one]
    exact hb
  support R hR x hx hK := by
    have hp := zero_lt_one.trans_le hR
    have hm : x ∈ ball (0:X) R := closedBall_subset_ball (half_lt_self hp) hK
    obtain ⟨y,hy,hn⟩ := mem_closure_iff.mp hx _ isOpen_ball hm
    refine hn ?_
    have he : (fun z => χ (R⁻¹ • z)) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      refine h₁ _ ?_
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
        inv_mul_lt_iff₀ hp,mul_one]
      exact mem_ball_zero_iff.mp hz
    exact (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))).trans (mvfderiv_const («I» := I) (1:ℝ))

omit hΛ h in
include hχ hc in
/-- The norms of the gradient of the cutoff are finite. -/
theorem gradient_finite (p : ℝ≥0∞) : eLpNorm (classicalGradient χ) p volume ≠ ⊤ :=
  (Sobolev.classicalGradient_memLp (hχ.of_le (by simp)) hc p).2.ne

end Norms

/-- **Lemma `st:a15-coulomb:exhaustion`.** The numbers `a` and `b` are finite, and every
larger exhaustion constant is allowed. -/
theorem exhaustion (hΛ : 1 ≤ Λ) (h : MetricWeights.Comparable g Λ) {χ : X → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hr : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (h₁ : ∀ x ∈ ball (0:X) 1, χ x = 1) :
    IsSlice hg ∧ IsSobolev hg (4 / √3 * Λ ^ (3/2:ℝ)) ∧
      eLpNorm (classicalGradient χ) ⊤ volume ≠ ⊤ ∧ eLpNorm (classicalGradient χ) 3 volume ≠ ⊤ ∧
      ∀ C : ℝ, max 1 (max (Λ ^ (1/2:ℝ) * (eLpNorm (classicalGradient χ) ⊤ volume).toReal)
        (Λ * (eLpNorm (classicalGradient χ) 3 volume).toReal)) ≤ C → IsExhausted hg C := by
  have hf := gradient_finite hχ hc
  refine ⟨⟨inferInstance,(ComparableCoordinates.complete hg hΛ h).2.2.2.2⟩,sobolev hg hΛ h,
    hf ⊤,hf 3,fun C hC => ⟨dilations hg hΛ h hχ hc hr h₁ ?_ ?_ hf⟩⟩
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hC

end Curvature.Coulomb
