import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measurability in dominated convergence

The example in (B8)(ii) of `st:sequence:background`. A probability on
the trivial sigma algebra of two points has no nonempty null sets.
Index n corresponds to the positive integer n+1 in the formula.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sequence.Background

inductive TwoPoint
  | left
  | right

instance : MeasurableSpace TwoPoint := ⊥

def probability : Measure TwoPoint := Measure.dirac .left

instance : IsProbabilityMeasure probability := by
  unfold probability
  infer_instance

theorem null_iff_empty (s : Set TwoPoint) : probability s = 0 ↔ s = ∅ := by
  constructor
  · intro hs
    obtain ⟨t,hst,ht,ht'⟩ := exists_measurable_superset_of_null hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp ht with rfl | rfl
    · exact subset_empty_iff.mp hst
    · simp at ht'
  · rintro rfl
    exact measure_empty

def exampleTerm (n : ℕ) : TwoPoint → ℝ
  | .left => 1
  | .right => 1 + 1 / ((n:ℝ)+1)

theorem example_not_measurable (n : ℕ) : ¬ AEStronglyMeasurable (exampleTerm n) probability := by
  intro hm
  have ha := hm.aemeasurable
  have he : exampleTerm n = ha.mk (exampleTerm n) := by
    have hz := (null_iff_empty _).mp (ae_iff.mp ha.ae_eq_mk)
    exact funext fun x => by
      by_contra hx
      exact (show x ∉ {x | ¬exampleTerm n x = ha.mk (exampleTerm n) x} by rw [hz]; simp) hx
  have hm' : Measurable (exampleTerm n) := he.symm ▸ ha.measurable_mk
  have h := MeasurableSpace.measurableSet_bot_iff.mp (hm' (measurableSet_Ioi (a := 1)))
  have h₁ : TwoPoint.right ∈ exampleTerm n ⁻¹' Ioi 1 :=
    lt_add_of_pos_right (1:ℝ) (by positivity : 0 < 1 / ((n:ℝ)+1))
  have h₀ : TwoPoint.left ∉ exampleTerm n ⁻¹' Ioi 1 := lt_irrefl (1:ℝ)
  rcases h with h | h
  · rw [h] at h₁
    exact h₁
  · rw [h] at h₀
    exact h₀ (mem_univ _)

theorem measurability_necessary :
    Integrable (fun _ : TwoPoint => (2:ℝ)) probability ∧
    (∀ n x, |exampleTerm n x| ≤ 2) ∧
    (∀ x, Tendsto (fun n => exampleTerm n x) atTop (𝓝 1)) ∧
    (∀ n, ¬ AEStronglyMeasurable (exampleTerm n) probability) ∧
    (∀ n, (∫ x, exampleTerm n x ∂probability) = 0) ∧
    (∫ _ : TwoPoint, (1:ℝ) ∂probability) = 1 ∧
    ¬ Tendsto (fun n => ∫ x, exampleTerm n x ∂probability) atTop
      (𝓝 (∫ _ : TwoPoint, (1:ℝ) ∂probability)) := by
  have h₀ (n) : (∫ x, exampleTerm n x ∂probability) = 0 :=
    integral_undef fun hi => example_not_measurable n hi.1
  have h₁ : (∫ _ : TwoPoint, (1:ℝ) ∂probability) = 1 := by simp
  refine ⟨integrable_const _,?_,?_,example_not_measurable,h₀,h₁,?_⟩
  · rintro n (_|_)
    · norm_num [exampleTerm]
    · have h : 1 / ((n:ℝ)+1) ≤ 1 := one_div_le_one_div_of_le (by norm_num)
        (show (1:ℝ) ≤ n+1 by simp) |>.trans_eq (by norm_num)
      rw [exampleTerm,abs_of_nonneg (by positivity)]
      linarith
  · rintro (_|_)
    · exact tendsto_const_nhds
    · simpa only [exampleTerm,add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  · simp_rw [h₀,h₁]
    exact fun h => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

end Curvature.Sequence.Background
