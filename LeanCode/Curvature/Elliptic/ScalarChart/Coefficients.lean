import Curvature.Elliptic.ScalarChart.Coefficients.Norms

/-!
# Coefficient and frame comparison for chart metrics

Part 7, `st:fd038-2:coefficients`. This collects the pointwise coefficient bounds, the
derivative formulas, the frame matrix bounds and the comparison of chart and leaf norms
with a single constant, chosen before the metric, the frame, the exponent, the arrays and
their dimensions. The sharp factors are in the modules `Coefficients.*`.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Initial.ForcedStrip (AmbientTensor)
open Initial.ForcedStrip.Norms (length change)
open ReferenceChart (Orthonormal read d D leafNorm tensorNorm)
open RicciCoordinates (part)
open Sobolev (classicalGradient axis)

universe u

/-- The statements for one chart metric `g` with the constant `C`. -/
structure Comparison (C : ℝ) (g : Field Mat) : Prop where
  /-- `|g⁻¹ - I| ≤ 2 |g - I|`. -/
  inverse : ∀ x, ‖(g x)⁻¹ - 1‖ ≤ 2 * ‖g x - 1‖
  /-- `|D g⁻¹| + |D ρ| + |b| ≤ C |D g|`. -/
  coefficients : ∀ x, ‖classicalGradient (fun y => (g y)⁻¹) x‖ + ‖classicalGradient (ρ g) x‖ +
    ‖b g x‖ ≤ C * ‖classicalGradient g x‖
  /-- The spatial derivative formulas. -/
  derivative : ∀ x i, part i (fun y => (g y)⁻¹) x = -(g x)⁻¹ * part i g x * (g x)⁻¹ ∧
    part i (ρ g) x = 1/2 * ρ g x * ((g x)⁻¹ * part i g x).trace
  /-- The matrix of an orthonormal frame and its transpose. -/
  frame : ∀ e, Orthonormal g e → ∀ x v,
    ((√2)⁻¹ * ‖v‖ ≤ ‖euclideanOperator (e x) v‖ ∧ ‖euclideanOperator (e x) v‖ ≤ √2 * ‖v‖) ∧
    (√2)⁻¹ * ‖v‖ ≤ ‖euclideanOperator (e x)ᵀ v‖ ∧ ‖euclideanOperator (e x)ᵀ v‖ ≤ √2 * ‖v‖
  /-- Chart and leaf norms of arrays of scalar entries. -/
  arrays : ∀ (V : Type u) [NormedAddCommGroup V] (F : Field V) (p : ℝ≥0∞), 1 ≤ p →
    leafNorm g p F ≤ ENNReal.ofReal C * eLpNorm F p volume ∧
    eLpNorm F p volume ≤ ENNReal.ofReal C * leafNorm g p F ∧
    (MemLp F p (ReferenceChart.leafMeasure g) ↔ MemLp F p volume)
  /-- Weak coordinate derivatives and frame derivatives, with `dF = Eᵀ DF`. -/
  gradients : ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (e : Field Mat) (F : Field V) (G : Field (Form V)) (p : ℝ≥0∞), Orthonormal g e →
    WeakGradient ⊤ F G → 1 ≤ p →
    d e F =ᵐ[volume] read e G ∧
    leafNorm g p (d e F) ≤ ENNReal.ofReal C * eLpNorm (D 1 F) p volume ∧
    eLpNorm (D 1 F) p volume ≤ ENNReal.ofReal C * leafNorm g p (d e F)
  /-- Tensor arrays, pointwise and in norm, with the factor `2^{1/2}` for each slot. -/
  tensors : ∀ (r t : ℕ) (U : Field (AmbientTensor r t)),
    (∀ x, (2:ℝ) ^ (-((↑(r+t) : ℝ)/2)) * ‖U x‖ ≤ length (g x) (U x) ∧
      length (g x) (U x) ≤ (2:ℝ) ^ ((↑(r+t) : ℝ)/2) * ‖U x‖) ∧
    (∀ e, Orthonormal g e → ∀ x, ‖change (e x)⁻¹ (e x)ᵀ (U x)‖ = length (g x) (U x)) ∧
    ∀ p : ℝ≥0∞, 1 ≤ p →
      tensorNorm g p U ≤ ENNReal.ofReal (C * (2:ℝ) ^ ((↑(r+t) : ℝ)/2)) * eLpNorm U p volume ∧
      eLpNorm U p volume ≤ ENNReal.ofReal (C * (2:ℝ) ^ ((↑(r+t) : ℝ)/2)) * tensorNorm g p U

private theorem absolute {p : ℝ≥0∞} (hp : 1 ≤ p) {a : ℝ} :
    ENNReal.ofReal ((2:ℝ) ^ (a + 3/(2*p.toReal))) ≤ ENNReal.ofReal (4 * (2:ℝ) ^ a) := by
  refine ENNReal.ofReal_le_ofReal ((factor_le a hp).trans ?_)
  rw [Real.rpow_add (by norm_num), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
  calc
    (2:ℝ) ^ (3/2:ℝ) ≤ (2:ℝ) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    _ = 4 := by norm_num

/-- One absolute constant for all chart metrics. -/
theorem comparison : ∃ C : ℝ, 0 < C ∧ ∀ g : Field Mat, Metric g → Comparison.{u} C g := by
  refine ⟨20, by norm_num, fun g hg => ?_⟩
  have hroot : 4 * (2:ℝ) ^ (1/2:ℝ) ≤ 20 := by
    have h : (2:ℝ) ^ (1/2:ℝ) ≤ (2:ℝ) ^ (1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  refine ⟨hg.inverse_sub, hg.coefficient_bound, fun x i => hg.spatial_derivative x (axis i),
    fun e he => hg.column_bounds he, fun V _ F p hp => ?_, fun V _ _ _ e F G p he hF hp => ?_,
    fun r t U => ⟨fun x => hg.length_bounds x (U x),
      fun e he x => hg.frame_components x (orthonormal_iff.mp he x) (U x), fun p hp => ?_⟩⟩
  · obtain ⟨⟨h₁, h₂⟩, hm⟩ := hg.array_norms F p
    have hc : ENNReal.ofReal ((2:ℝ) ^ (3/(2*p.toReal))) ≤ ENNReal.ofReal 20 := by
      have h := absolute hp (a := 0)
      rw [zero_add, Real.rpow_zero, mul_one] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (by norm_num))
    exact ⟨h₁.trans (mul_le_mul_left hc _), h₂.trans (mul_le_mul_left hc _), hm⟩
  · obtain ⟨hd, hD, h₁, h₂⟩ := hg.gradient_norms he hF p
    have hc := (absolute hp (a := 1/2)).trans (ENNReal.ofReal_le_ofReal hroot)
    rw [hD]
    exact ⟨hd, h₁.trans (mul_le_mul_left hc _), h₂.trans (mul_le_mul_left hc _)⟩
  · obtain ⟨h₁, h₂⟩ := hg.tensor_norms U p
    have hc := (absolute hp (a := (↑(r+t) : ℝ)/2)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 20) (Real.rpow_nonneg (by norm_num) _)))
    exact ⟨h₁.trans (mul_le_mul_left hc _), h₂.trans (mul_le_mul_left hc _)⟩

end Curvature.Elliptic.ScalarChart
