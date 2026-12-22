import Curvature.FIO.Coupled.Fourier
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite rectangular multipliers and passage to the limit

Lemma `st:initial-dd:near-supply:series`. A coefficient depends on
space and its indicator on frequency. Each indicator is intersected
with the actual spectral set before using the single-set hypothesis.
No disjointness of the approximating rectangles is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.RectangularLimit
open FIO (X)

variable {S : Set X} {K : X → X → ℂ} {M C : ℝ} (hS : MeasurableSet S)
    (hK : Measurable (Function.uncurry K)) (hi : ∀ x, IntegrableOn (K x) S)
    (hM : 0 ≤ M) (hb : ∀ E : Set X, MeasurableSet E → E ⊆ S →
      eLpNorm (fun x => ∫ ξ in E, K x ξ) 2 volume ≤ ENNReal.ofReal M)

section Finite

variable {ι : Type} [Fintype ι] (c : ι → X → ℂ) (E : ι → Set X) (w : ι → ℝ)
    (hc : ∀ i, Measurable (c i)) (hE : ∀ i, MeasurableSet (E i))
    (hw : ∀ i x, ‖c i x‖ ≤ w i) (hs : ∑ i, w i ≤ C)

def mask (x ξ : X) := ∑ i, (E i).indicator (fun _ => c i x) ξ

def output (K : X → X → ℂ) (S : Set X) (x : X) :=
  ∫ ξ in S, K x ξ * mask c E x ξ

include hE in
theorem mask_measurable (x : X) : Measurable (mask c E x) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hE i)

include hw hs in
theorem mask_le (x ξ : X) : ‖mask c E x ξ‖ ≤ C := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ => ?_).trans hs)
  by_cases h : ξ ∈ E i
  · rw [indicator_of_mem h]
    exact hw i x
  rw [indicator_of_notMem h,norm_zero]
  exact (norm_nonneg _).trans (hw i x)

def term (K : X → X → ℂ) (S : Set X) (i : ι) (x : X) :=
  c i x * ∫ ξ in S ∩ E i, K x ξ

include hi hE in
theorem expansion : output c E K S = ∑ i, term c E K S i := by
  funext x
  have he (ξ : X) : K x ξ * mask c E x ξ =
      ∑ i, (E i).indicator (fun ξ => c i x * K x ξ) ξ := by
    rw [mask,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ξ ∈ E i <;> simp [h,mul_comm]
  have ha (i : ι) (_ : i ∈ Finset.univ) :
      Integrable ((E i).indicator (fun ξ => c i x * K x ξ)) (volume.restrict S) :=
    ((hi x).const_mul (c i x)).indicator (hE i)
  simp only [output,he,integral_finsetSum _ ha,Finset.sum_apply,term]
  exact Finset.sum_congr rfl fun i _ => by rw [setIntegral_indicator (hE i),integral_const_mul]

omit [Fintype ι] in
include hK hc in
theorem measurable_term (i : ι) : Measurable (term c E K S i) :=
  (hc i).mul hK.stronglyMeasurable.integral_prod_right'.measurable

include hS hK hi hM hb hc hE hw hs in
theorem finite :
    Measurable (output c E K S) ∧ eLpNorm (output c E K S) 2 volume ≤ ENNReal.ofReal (C * M) := by
  have hm := measurable_term (S := S) hK c E hc
  have hn (i) : 0 ≤ w i := (norm_nonneg _).trans (hw i 0)
  rw [expansion hi c E hE]
  refine ⟨?_,?_⟩
  · simpa only [← Finset.sum_apply] using Finset.measurable_fun_sum Finset.univ (fun i _ => hm i)
  refine (eLpNorm_sum_le (fun i _ => (hm i).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  refine le_trans (b := ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal M) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    have he (x : X) : ‖term c E K S i x‖ ≤ w i * ‖∫ ξ in S ∩ E i, K x ξ‖ := by
      rw [term,norm_mul]
      exact mul_le_mul_of_nonneg_right (hw i x) (norm_nonneg _)
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 2).trans
      (mul_le_mul_right (hb _ (hS.inter (hE i)) inter_subset_left) _)
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => hn i)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs hM)

end Finite

include hS hK hi hM hb

theorem estimate {v : X → X → ℂ}
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] (c : ∀ n, ι n → X → ℂ)
    (E : ∀ n, ι n → Set X) (w : ∀ n, ι n → ℝ)
    (hc : ∀ n i, Measurable (c n i)) (hE : ∀ n i, MeasurableSet (E n i))
    (hw : ∀ n i x, ‖c n i x‖ ≤ w n i) (hs : ∀ n, ∑ i, w n i ≤ C)
    (ht : ∀ x ξ, ξ ∈ S → Tendsto (fun n => ∑ i, (E n i).indicator (fun _ => c n i x) ξ)
      atTop (𝓝 (v x ξ))) :
    eLpNorm (fun x => ∫ ξ in S, K x ξ * v x ξ) 2 volume ≤ ENNReal.ofReal (C * M) := by
  have ha (n : ℕ) := finite hS hK hi hM hb (c n) (E n) (w n) (hc n) (hE n) (hw n) (hs n)
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun n => output (c n) (E n) K S)
    (.of_forall fun n => (ha n).2) (fun n => (ha n).1.aestronglyMeasurable) (.of_forall fun x => ?_)
  unfold output
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖K x ξ‖ * C) (fun n => ?_)
    ((hi x).norm.mul_const C) (fun n => .of_forall fun ξ => ?_) ?_
  · exact ((hK.of_uncurry_left).mul (mask_measurable (c n) (E n) (hE n) x)).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (mask_le (c n) (E n) (w n) (hw n) (hs n) x ξ) (norm_nonneg _)
  filter_upwards [ae_restrict_mem hS] with ξ hξ
  exact (ht x ξ hξ).const_mul _

end Curvature.Initial.RectangularLimit
