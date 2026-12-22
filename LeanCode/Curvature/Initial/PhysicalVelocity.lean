import Curvature.Initial.PhysicalVelocity.Estimate

/-!
# Physical velocity on the region of differing metrics

Theorem `st:physical-metric:word-transfer:estimate`. A single
constant is chosen before both metrics, the phase, the sign
and the annular input. The output is represented in the usual
first Sobolev space, with separate bounds on its physical L²
class and its weak gradient.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign Dstar p δ)
open FIO.Coercivity (AnnularBound)

theorem transfer {g h : Field} {u : Seed} {σ : Sign} {A C : ℝ} (D : Input g h u)
    (H : Multipliers g h u σ C) (hM : AnnularBound (p u σ) one A) (ha : 0 ≤ A) (hc : 0 ≤ C) :
    AnnularBound (p u σ) (correction g h u σ) (constant A C * d g h) := by
  intro f
  have hd := d_nonneg g h
  have ht := cost_nonneg ha hc
  have hr := partCost_nonneg ha hc
  have hv := Inversion.integral_smooth (Inversion.p_smooth D.data σ) (D.correction_smooth σ) f
  obtain ⟨v,he,h₀,h₁⟩ := realize (hv.of_le (by simp))
    (mul_nonneg (mul_nonneg ht hd) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hr hd) (norm_nonneg _))
    (value_estimate D H hM ha hc f) (partial_estimate D H hM ha hc f)
  refine ⟨v,he,h₀.trans ?_,h₁.trans ?_⟩
  · have hh : cost A C ≤ constant A C := by unfold constant; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hd) (norm_nonneg _)
  have hh : 3 * partCost A C ≤ constant A C := by unfold constant; linarith
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hd) (norm_nonneg _)

theorem estimate (A : ℝ) (ha : 1 ≤ A) :
    ∃ C_P : ℝ, 1 ≤ C_P ∧ ∀ {g h : Field} {u : Seed} {σ : Sign},
      Inversion.Data g h u (3/2) → Annulus.Defects.comparison h →
      EqOn g h (Metric.ball 0 (3/4)) → Outer A u σ →
      AnnularBound (p u σ) one A → δ g h ≤ 1/128 →
      AnnularBound (p u σ) (correction g h u σ) (C_P * (δ g h).toReal) := by
  have hA := zero_le_one.trans ha
  obtain ⟨C,hC,hh⟩ := uniform_multipliers hA
  have hc := zero_le_one.trans hC
  refine ⟨constant A C,one_le hA hc,?_⟩
  intro g h u σ D hbar he ho hm hs
  have hi : Input g h u := ⟨D,hbar,he,hs⟩
  exact transfer hi (hh hi ho) hm hA hc

end Curvature.Initial.PhysicalVelocity
