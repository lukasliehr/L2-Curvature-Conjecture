import Curvature.Coulomb.InitialFrame.Arrays

/-!
# The estimates of the initial Coulomb frame

For Corollary `st:coulomb:initial`, display `repair:coulomb:conclusion`. The supremum lemma gives
`‖A‖_{p,g} + ‖dφ‖_{p,g} ≤ Cη` for `2 ≤ p ≤ 6`, and these bounds transfer to `dx`. The Christoffel
correction to `DA` costs `C ‖Dg‖₃ ‖A‖₆ = O(η²)`. The product formula for `D f₀` uses `|DO| ≤ |Dφ|`
and `|DE| ≤ C |Dg|`. All constants are chosen before the datum.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open CoordinateDensity (matrix)
open Harmonic (X)
open Sobolev (classicalGradient)
open Canonical (columns comparisonCost comparisonCost_pos lowCost lowCost_pos rootMap)

local notation "I" => 𝓘(ℝ, X)

variable {g : BilinearField I X} {k : Field X ℝ 2}

/-- The factor `C₁ C_E` of the gauge theorem. -/
def gaugeCost : ℝ := gaugeConstant sobolevConstant 1 * canonicalConstant

theorem gaugeCost_pos : 0 < gaugeCost :=
  mul_pos (zero_lt_one.trans_le (gaugeConstant_one_le one_le_sobolevConstant))
    (zero_lt_one.trans_le one_le_canonicalConstant)

/-- The factor of the bounds in `Lᵖ(dx)` for `2 ≤ p ≤ 6` of the arrays of `A` and `dφ`. -/
def formCost : ℝ := comparisonCost 1 * ((1 + sobolevConstant) * gaugeCost)

theorem formCost_pos : 0 < formCost :=
  mul_pos (comparisonCost_pos 1) (mul_pos (by linarith [one_le_sobolevConstant]) gaugeCost_pos)

namespace SmallDatum

variable (h : SmallDatum g k)
include h

/-- The intrinsic norms separately. -/
theorem intrinsic_sizes :
    let A := rotational h.riemannian.toSmoothMetric (initialFrame g)
    let φ := (logarithm g).representative
    normH1 h.riemannian A (cov h.riemannian.toSmoothMetric A) ≤ gaugeCost * (eta g k).toReal ∧
      normX h.riemannian (differential φ) (cov h.riemannian.toSmoothMetric (differential φ)) ≤
        gaugeCost * (eta g k).toReal := by
  intro A φ
  have h₁ := h.gauge_sizes.2
  have h₂ : 0 ≤ normH1 h.riemannian A (cov h.riemannian.toSmoothMetric A) :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h₃ : 0 ≤ normX h.riemannian (differential φ)
      (cov h.riemannian.toSmoothMetric (differential φ)) :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [← mul_assoc] at h₁
  exact ⟨(le_add_of_nonneg_right h₃).trans h₁, (le_add_of_nonneg_left h₂).trans h₁⟩

theorem connection_smooth :
    Smooth (rotational h.riemannian.toSmoothMetric (initialFrame g)) :=
  rotational_smooth h.riemannian h.frame

/-- The bounds of the arrays of `A` and `dφ` in `Lᵖ(dx)` for `2 ≤ p ≤ 6`. -/
theorem form_norms {p : ℝ≥0∞} (hp : p ∈ Icc 2 6) :
    eLpNorm (slotArray (rotational h.riemannian.toSmoothMetric (initialFrame g))) p volume ≤
        ENNReal.ofReal formCost * eta g k ∧
      eLpNorm (slotArray (differential (logarithm g).representative)) p volume ≤
        ENNReal.ofReal formCost * eta g k := by
  have hS := h.canonical.2.2.2.1
  have hc : 0 ≤ 1 + sobolevConstant := by linarith [one_le_sobolevConstant]
  have hn := mul_nonneg hc gaugeCost_pos.le
  have h₁ : 1 ≤ p := one_le_two.trans hp.1
  obtain ⟨hm, hs⟩ := smooth_interpolate hS h.canonical.2.2.1 h.connection_smooth
    h.gauge_sizes.1.1 hp
  obtain ⟨hm', hs'⟩ := IsX.gradient_bound hS h.gauge_sizes.1.2 hp
  constructor
  · refine h.array_norm h₁ hm hn (hs.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.intrinsic_sizes.1 hc
  · refine h.array_norm h₁ hm' hn (hs'.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.intrinsic_sizes.2 hc

/-- The array of the covariant derivative of `A` in `L²(dx)`. -/
theorem derivative_norm : eLpNorm (slotArray (cov h.riemannian.toSmoothMetric
    (rotational h.riemannian.toSmoothMetric (initialFrame g)))) 2 volume ≤
      ENNReal.ofReal (comparisonCost 2 * gaugeCost) * eta g k :=
  h.array_norm one_le_two h.gauge_sizes.1.1.derivative gaugeCost_pos.le
    ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans h.intrinsic_sizes.1)

/-- The coordinate derivatives of `A` in `L²(dx)`, with the Christoffel correction. -/
theorem gradient_norm : eLpNorm (classicalGradient (components
    (rotational h.riemannian.toSmoothMetric (initialFrame g)))) 2 volume ≤
      ENNReal.ofReal (9 * (comparisonCost 2 * gaugeCost) + 81 * (lowCost * formCost)) *
        eta g k := by
  let A := rotational h.riemannian.toSmoothMetric (initialFrame g)
  have hA : Smooth A := h.connection_smooth
  have hg : ContDiff ℝ ∞ (matrix g) := matrix_smooth h.riemannian
  have m₁ : AEStronglyMeasurable (fun x => ‖slotArray (cov h.riemannian.toSmoothMetric A) x‖)
      volume := (hA.derivative h.riemannian.toSmoothMetric).slotArray.continuous.norm
        |>.aestronglyMeasurable
  have m₂ : AEStronglyMeasurable (fun x => ‖classicalGradient (matrix g) x‖) volume :=
    (Canonical.gradient_smooth hg).continuous.norm.aestronglyMeasurable
  have m₃ : AEStronglyMeasurable (fun x => ‖slotArray A x‖) volume :=
    hA.slotArray.continuous.norm.aestronglyMeasurable
  have h₁ := two_terms (f := classicalGradient (components A)) (by norm_num : (0:ℝ) ≤ 9)
    (by norm_num : (0:ℝ) ≤ 81) m₁ (m₂.mul m₃) one_le_two
    (components_gradient_le h.riemannian h.band hA)
  refine h₁.trans (collect (by norm_num)
    (mul_nonneg (comparisonCost_pos 2).le gaugeCost_pos.le) (by norm_num)
      (mul_nonneg lowCost_pos.le formCost_pos.le) ?_ ?_)
  · rw [eLpNorm_norm]
    exact h.derivative_norm
  · refine (holder_three_six m₂ m₃).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]
    have h₂ := (Canonical.low_norms h.riemannian h.eta_le_half).1 3
      ⟨by norm_num, by norm_num⟩
    have h₃ : eta g k ≤ 1 := h.eta_le_half.trans (by
      rw [one_div]; exact ENNReal.inv_le_one.mpr one_le_two)
    have h₄ : ENNReal.ofReal lowCost * eta g k ≤ ENNReal.ofReal lowCost :=
      (mul_le_mul_right h₃ _).trans_eq (mul_one _)
    refine (mul_le_mul' (h₂.trans h₄) (h.form_norms ⟨by norm_num, le_rfl⟩).1).trans_eq ?_
    rw [ENNReal.ofReal_mul lowCost_pos.le, mul_assoc]

theorem connection_norm {p : ℝ≥0∞} (hp : p ∈ Icc 2 6) : eLpNorm (components
    (rotational h.riemannian.toSmoothMetric (initialFrame g))) p volume ≤
      ENNReal.ofReal (3 * formCost) * eta g k := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => components_le _ x) p).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
  exact mul_le_mul_right (h.form_norms hp).1 _

end SmallDatum

/-! ### The columns -/

/-- The columns `E = g^{-1/2}` in the band, with one constant for all metrics. -/
theorem exists_root_bounds : ∃ R : ℝ, 0 ≤ R ∧ ∀ (g : BilinearField I X) (k : Field X ℝ 2),
    SmallDatum g k → ∀ x, ‖frameArray fun j => columns g j x‖ ≤ R ∧
      ‖classicalGradient (fun y => frameArray fun j => columns g j y) x‖ ≤
        R * ‖classicalGradient (matrix g) x‖ := by
  obtain ⟨a, ha₀, ha⟩ := Canonical.value_bounds Canonical.rootSlope_family Canonical.positive_open
    Canonical.band_compact Canonical.band_positive
  obtain ⟨b, hb⟩ := Canonical.band_compact.exists_bound_of_continuousOn
    (Canonical.rootMap_smooth.continuousOn.mono Canonical.band_positive)
  refine ⟨max a b, ha₀.trans (le_max_left _ _), fun g k h x => ⟨?_, ?_⟩⟩
  · exact (hb _ (h.band x)).trans (le_max_right _ _)
  · refine (congrArg norm (Canonical.columns_gradient h.riemannian h.band x)).trans_le ?_
    refine ((ha (matrix g) (matrix_smooth h.riemannian) h.band x).1).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- The derivatives of the frame in `Lᵖ(dx)` for `2 ≤ p ≤ 6` and its supremum. -/
theorem SmallDatum.frame_norms (h : SmallDatum g k) {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∀ x, ‖frameArray fun j => columns g j x‖ ≤ R ∧
      ‖classicalGradient (fun y => frameArray fun j => columns g j y) x‖ ≤
        R * ‖classicalGradient (matrix g) x‖) :
    (∀ x, ‖frameArray fun j => initialFrame g j x‖ ≤ 2 * R) ∧ ∀ p ∈ Icc (2:ℝ≥0∞) 6,
      eLpNorm (classicalGradient fun x => frameArray fun j => initialFrame g j x) p volume ≤
        ENNReal.ofReal (6 * R * lowCost + 9 * R * formCost) * eta g k := by
  have hφ := h.logarithm_smooth
  have hg : ContDiff ℝ ∞ (matrix g) := matrix_smooth h.riemannian
  constructor
  · intro x
    rw [frameArray_initial]
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul (norm_rotation _ x) (hR x).1 (norm_nonneg _) (by norm_num)
  · intro p hp
    have hd : Smooth (differential (logarithm g).representative) := by
      have h₁ := (smooth_function.mpr hφ.contMDiff).derivative h.riemannian.toSmoothMetric
      rwa [differential_eq h.riemannian.toSmoothMetric hφ.contMDiff] at h₁
    have m₂ : AEStronglyMeasurable (fun x => ‖classicalGradient (matrix g) x‖) volume :=
      (Canonical.gradient_smooth hg).continuous.norm.aestronglyMeasurable
    have m₃ : AEStronglyMeasurable
        (fun x => ‖slotArray (differential (logarithm g).representative) x‖) volume :=
      hd.slotArray.continuous.norm.aestronglyMeasurable
    have hb (x : X) : ‖classicalGradient (fun x => frameArray fun j => initialFrame g j x) x‖ ≤
        6 * R * ‖classicalGradient (matrix g) x‖ +
          9 * R * ‖slotArray (differential (logarithm g).representative) x‖ := by
      have he : (fun x => frameArray fun j => initialFrame g j x) =
          fun x => (frameArray fun j => columns g j x) * rotation g x := funext frameArray_initial
      have h₁ := gradient_product_le h.columns_array_smooth h.rotation_smooth x
      have h₂ : ‖classicalGradient (rotation g) x‖ ≤
          3 * ‖slotArray (differential (logarithm g).representative) x‖ :=
        (gradient_rotation hφ x).trans (gradient_differential_le x)
      have h₃ := mul_le_mul (hR x).2 (norm_rotation (logarithm g) x) (norm_nonneg _)
        (mul_nonneg hR₀ (norm_nonneg _))
      have h₄ := mul_le_mul (hR x).1 h₂ (norm_nonneg _) hR₀
      refine (congrArg (fun F => ‖classicalGradient F x‖) he).trans_le (h₁.trans ?_)
      refine (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by norm_num)).trans_eq ?_
      ring
    refine (two_terms (by positivity) (by positivity) m₂ m₃ (one_le_two.trans hp.1) hb).trans
      (collect (by positivity) lowCost_pos.le (by positivity) formCost_pos.le ?_ ?_)
    · rw [eLpNorm_norm]
      exact (Canonical.low_norms h.riemannian h.eta_le_half).1 p hp
    · rw [eLpNorm_norm]
      exact (h.form_norms hp).2

/-- All estimates with one constant, chosen before the datum. -/
theorem exists_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : BilinearField I X) (k : Field X ℝ 2)
    (h : SmallDatum g k),
    let A := rotational h.riemannian.toSmoothMetric (initialFrame g)
    (∀ x, ‖frameArray fun j => initialFrame g j x‖ ≤ C) ∧
    (∀ p ∈ Icc (2:ℝ≥0∞) 6,
      eLpNorm (classicalGradient fun x => frameArray fun j => initialFrame g j x) p volume ≤
        ENNReal.ofReal C * eta g k ∧
      eLpNorm (components A) p volume ≤ ENNReal.ofReal C * eta g k) ∧
    eLpNorm (classicalGradient (components A)) 2 volume ≤ ENNReal.ofReal C * eta g k ∧
    ENNReal.ofReal (normH1 h.riemannian A (cov h.riemannian.toSmoothMetric A)) ≤
      ENNReal.ofReal C * eta g k := by
  obtain ⟨R, hR₀, hR⟩ := exists_root_bounds
  have hl := lowCost_pos
  have hf := formCost_pos
  have hc := gaugeCost_pos
  let c₁ : ℝ := 2 * R
  let c₂ : ℝ := 6 * R * lowCost + 9 * R * formCost
  let c₃ : ℝ := 3 * formCost
  let c₄ : ℝ := 9 * (comparisonCost 2 * gaugeCost) + 81 * (lowCost * formCost)
  have h₁ : 0 ≤ c₁ := by positivity
  have h₂ : 0 ≤ c₂ := by positivity
  have h₃ : 0 ≤ c₃ := by positivity
  have h₄ : 0 ≤ c₄ := add_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (comparisonCost_pos 2).le hc.le)) (by positivity)
  refine ⟨1 + c₁ + c₂ + c₃ + c₄ + gaugeCost, by linarith, fun g k h => ?_⟩
  have hm {s : ℝ≥0∞} {c : ℝ} (hs : s ≤ ENNReal.ofReal c * eta g k)
      (hle : c ≤ 1 + c₁ + c₂ + c₃ + c₄ + gaugeCost) :
      s ≤ ENNReal.ofReal (1 + c₁ + c₂ + c₃ + c₄ + gaugeCost) * eta g k :=
    hs.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _)
  have hF := h.frame_norms hR₀ (hR g k h)
  refine ⟨fun x => (hF.1 x).trans ?_, fun p hp => ⟨hm (hF.2 p hp) ?_, hm (h.connection_norm hp) ?_⟩,
    hm h.gradient_norm ?_, hm (c := gaugeCost) ?_ ?_⟩
  · change c₁ ≤ _
    linarith
  · change c₂ ≤ _
    linarith
  · change c₃ ≤ _
    linarith
  · change c₄ ≤ _
    linarith
  · refine (ENNReal.ofReal_le_ofReal h.intrinsic_sizes.1).trans_eq ?_
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal h.datum.eta_lt_top.ne]
  · linarith

end Curvature.Coulomb.InitialFrame
