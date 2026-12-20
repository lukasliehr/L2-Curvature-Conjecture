import Curvature.Harmonic.Transition.Absorption.Limit

/-!
# Closing the two differentiated transition estimates

For `st:fd019-2:atlas`, Step 3, the same assertion applies to the
families of first and second ordered derivatives after localization.
Only the principal-part inequality has to hold on a tail. Both the
coefficient of the nonlinear term and the sequence of errors may
depend on the indicated component.
-/

open Filter MeasureTheory
open scoped ENNReal Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField)
open RicciCoordinates (part)
open Absorption

variable {ι : Type*} [Fintype ι] {V : Set X} {A : ℕ → MetricField} {u : ι → ℕ → Scalar}

theorem absorption_eventually (hV : IsOpen V) (hA : ∀ n, ContDiffOn ℝ ∞ (A n) V)
    (ha : ∀ n, ∀ x ∈ V, ‖A n x - 1‖ ≤ 1/2)
    (hu : ∀ i n, ContDiffOn ℝ ∞ (u i n) V) (hk : ∀ i n, HasCompactSupport (u i n))
    (hs : ∀ i n, tsupport (u i n) ⊆ V) (hl : ∀ i, Small V 1 (u i))
    (hp : ∀ i, ∃ (C : ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (eLpNorm (principal (A n) (u i n)) 2 (volume.restrict V)).toReal ≤
        b n + C * ∑ j, ((eLpNorm (u j n) ⊤ (volume.restrict V)).toReal +
          ∑ a, (eLpNorm (part a (u j n)) 3 (volume.restrict V)).toReal)) :
    (∀ i, Small V 2 (u i)) ∧ ∀ i, TendstoUniformlyOn (u i) 0 atTop V := by
  have hw (i n) := smooth hV (hu i n) (hs i n)
  have ht : ∀ i, Tendsto (fun n => hessSize V (u i n)) atTop (𝓝 0) := by
    refine hessian_limit hw hk hs hl (fun i => ?_)
    obtain ⟨C,b,hb,hp'⟩ := hp i
    refine ⟨C,b,hb,?_⟩
    filter_upwards [hp'] with n hn
    exact (principal_bound hV (hA n) (ha n) (hw i n) (hk i n) (hs i n)).trans
      (mul_le_mul_of_nonneg_left hn (by norm_num))
  exact ⟨fun i => small_two (hw i) (hk i) (hl i) (ht i),
    fun i => uniform_limit (hw i) (hk i) (hs i) (hl i) (ht i)⟩

theorem absorption (hV : IsOpen V) (hA : ∀ n, ContDiffOn ℝ ∞ (A n) V)
    (ha : ∀ n, ∀ x ∈ V, ‖A n x - 1‖ ≤ 1/2)
    (hu : ∀ i n, ContDiffOn ℝ ∞ (u i n) V) (hk : ∀ i n, HasCompactSupport (u i n))
    (hs : ∀ i n, tsupport (u i n) ⊆ V) (hl : ∀ i, Small V 1 (u i))
    (hp : ∀ i, ∃ (C : ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧ ∀ n,
      (eLpNorm (principal (A n) (u i n)) 2 (volume.restrict V)).toReal ≤
        b n + C * ∑ j, ((eLpNorm (u j n) ⊤ (volume.restrict V)).toReal +
          ∑ a, (eLpNorm (part a (u j n)) 3 (volume.restrict V)).toReal)) :
    (∀ i, Small V 2 (u i)) ∧ ∀ i, TendstoUniformlyOn (u i) 0 atTop V := by
  refine absorption_eventually hV hA ha hu hk hs hl (fun i => ?_)
  obtain ⟨C,b,hb,hp'⟩ := hp i
  exact ⟨C,b,hb,.of_forall hp'⟩

end Curvature.Harmonic.Transition
