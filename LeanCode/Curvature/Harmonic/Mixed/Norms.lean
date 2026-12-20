import Curvature.Harmonic.Mixed

/-!
# Comparing simultaneous convergence with convergence of the two norms

For the smooth representatives used in `st:harmonic-b:notation` and
`st:fd019-2:compose-cutoff`, the ordered arrays are the weak partials
by `LimitNotation.classicalArray_weak`. The finite sums here include
the order zero array, with the empty-domain errors equal to zero.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Harmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LimitNotation

/-- The square-sum Sobolev norm evaluated on classical representatives. -/
def hSize (U : Set X) (m : ℕ) (u : X → E) : ℝ≥0∞ :=
  (∑ j ∈ range (m+1), eLpNorm (classicalArray j u) 2 (volume.restrict U) ^ 2) ^ (1/2:ℝ)

theorem hSize_empty (m : ℕ) (u : X → E) : hSize ∅ m u = 0 := by
  simp [hSize]

theorem le_hSize (U : Set X) {j m : ℕ} (hj : j ≤ m) (u : X → E) :
    eLpNorm (classicalArray j u) 2 (volume.restrict U) ≤ hSize U m u := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [hSize,← ENNReal.rpow_mul,one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_two]
  exact single_le_sum (f := fun i => eLpNorm (classicalArray i u) 2
    (volume.restrict U) ^ 2) (fun _ _ => zero_le) (mem_range.mpr (Nat.lt_succ_of_le hj))

end LimitNotation

open LimitNotation

theorem Mixed.iff_norms {O : Set X} {f : ℕ → X → E} {u : X → E} :
    Mixed O f u ↔ Tendsto (fun n => cSize O 2 (f n - u)) atTop (𝓝 0) ∧
      Tendsto (fun n => hSize O 3 (f n - u)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hc := tendsto_finsetSum (range (2+1)) fun j hj =>
      h.sup j (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [sum_const_zero] at hc
    have ht := tendsto_finsetSum (range (3+1)) fun j hj =>
      (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp
        (h.two j (Nat.le_of_lt_succ (mem_range.mp hj)))
    simp only [Function.comp_def, ENNReal.rpow_two, zero_pow (by decide : (2:ℕ) ≠ 0),
      sum_const_zero] at ht
    refine ⟨hc,?_⟩
    have hh := (ENNReal.continuous_rpow_const (y := 1/2)).continuousAt.tendsto.comp ht
    rwa [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hh
  · rintro ⟨hc,ht⟩
    exact ⟨fun j hj => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
        (fun _ => zero_le) (fun n => single_le_sum
          (f := fun i => Sobolev.Morrey.supSize O (classicalArray i (f n - u)))
          (fun _ _ => zero_le) (mem_range.mpr (Nat.lt_succ_of_le hj))),
      fun j hj => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) fun _ => le_hSize _ hj _⟩

end Curvature.Harmonic
