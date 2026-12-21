import Curvature.Einstein.CanonicalSlab.State.Correction

/-!
# Canonical initial state at a prescribed order

Part 5, Lemma 27.51 (`st:fm029-10:canonical-state`). All constants are
chosen before the metric and the second form. Finiteness at the prescribed
order suffices, with no decay or constraint equation on the data.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.CanonicalSlab

open ConstraintFields (Field Patch)
open EndWaves.Slab (raw)
open Iteration (size)
open Extension.Ball.Density (D₁)
open Weighted (MemSobolev)
open State (weight rawFactor rawFactor_nonneg raw_estimate corrected corrected_estimate)

variable {Λ : ℝ} {r : ℕ}

open scoped Matrix.Norms.L2Operator in
def State.sample (hΛ : 1 ≤ Λ) {h k : Field} (hp : Patch univ h k)
    (hb : ∀ x, Weighted.TensorChange.Comparable (h x) Λ⁻¹ Λ) :
    Iteration.Commutator.Slice (Filled.outer hΛ) where
  G := initialMetric h
  V := raw h k
  Y := raw h k
  smoothG := EndWaves.Slab.initial_smooth hp
  smoothV := EndWaves.Slab.raw_smooth hp
  smoothY := EndWaves.Slab.raw_smooth hp
  values := Iteration.initial_outer hΛ (by
    intro x
    have he : Reduction.decode (initialMetric h x) = CanonicalData.g₀ h x :=
      congrFun (pull_initial h k).1 x
    rw [he]
    exact data_values hp (Λ := Λ) hb x)
  gradient := fun x j => (Iteration.initialState_space _ _ x j).symm

open scoped Matrix.Norms.Frobenius

theorem canonical_state (hΛ : 1 ≤ Λ) (hr : 2 ≤ r) :
    ∃ D : ℝ, 0 < D ∧ ∀ h k : Field, Patch univ h k →
      (∀ x, Weighted.TensorChange.Comparable (h x) Λ⁻¹ Λ) →
      MemSobolev ⊤ r (D₁ h) → MemSobolev ⊤ r k →
      MemSobolev ⊤ r (initial h k) ∧
      size r (initial h k) ≤ D * (1 + inputSize 2 h k)^r * inputSize r h k := by
  obtain ⟨C,hC,hc⟩ := corrected_estimate (Filled.outer hΛ) hr
  have hc₂ := rawFactor_nonneg 2
  have hcr := rawFactor_nonneg r
  let D := C * (1 + rawFactor 2)^r * rawFactor r
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by positivity,fun h k hp hb hh hk => ?_⟩
  obtain ⟨hm,hv⟩ := raw_estimate hp hh hk
  have hl := (raw_estimate hp (hh.lower_order hr) (hk.lower_order hr)).2
  have hf : MemSobolev ⊤ r (initial h k) ∧
      size r (initial h k) ≤ C * weight r (raw h k) := by
    rw [corrected h k hp]
    exact hc (State.sample hΛ hp hb) hm
  refine ⟨hf.1,hf.2.trans ?_⟩
  have h₂ := inputSize_nonneg 2 h k
  have h₀ := inputSize_nonneg r h k
  have hl' : 1 + size 2 (raw h k) ≤ (1 + rawFactor 2) * (1 + inputSize 2 h k) := by
    linarith
  have hs : 0 ≤ size 2 (raw h k) := ENNReal.toReal_nonneg
  have ht : 0 ≤ size r (raw h k) := ENNReal.toReal_nonneg
  calc
    _ ≤ C * (((1 + rawFactor 2) * (1 + inputSize 2 h k))^r *
        (rawFactor r * inputSize r h k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) hl' _) hv ht
        (by positivity)) hC
    _ = D * (1 + inputSize 2 h k)^r * inputSize r h k := by unfold D; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (pow_nonneg (by positivity) r)) h₀

end Curvature.Einstein.CanonicalSlab
