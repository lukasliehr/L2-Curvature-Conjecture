import Curvature.Einstein.EndWaves.Curvature.Estimate
import Curvature.Einstein.EndWaves.Flux

/-!
# Curvature integrated on a graph over the end coordinates

Step 5 of `st:fe001-1:waves`. The pointwise estimate precedes the
restriction. Integrate with base Lebesgue measure, retaining the exact
finite sum over curvature orders and the same slope for every wave.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff Topology ENNReal

noncomputable section

namespace Curvature.Einstein.EndWaves
open Iteration (Uniform Domain openSlab isOpen_openSlab metricField size)
open Reduction (State E)

theorem curvature_integral (m : ℕ) (M : ℝ) (hm : 1 ≤ m) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {T R : ℝ} {D : ℕ → ℕ → ℝ} {G₀ v₀ : Domain → E}
      {G : Iteration.Field E} {U : Iteration.Field State},
      Uniform 4 T R D G₀ v₀ G U → ∀ f : Domain → ℝ, Continuous f →
      (∀ x, f x ∈ Ioo (-T) T) → (∀ x, size (m+1) (U (f x)) ≤ M) →
      (∑ j ∈ Finset.range (m+1), ∫⁻ x, ENNReal.ofReal (curvatureSq G j (point (f x) x))) ≤
        ENNReal.ofReal C * ∫⁻ x, ‖Z (m+1) (U (f x)) x‖ₑ ^ 2 := by
  obtain ⟨C,hC,h⟩ := curvature_estimate m M hm hM
  refine ⟨C,hC,?_⟩
  intro T R D G₀ v₀ G U sol f hf ht hu
  have hp : Continuous (fun x => point (f x) x) := spacetime.continuous.comp (hf.prodMk continuous_id)
  have he (x : Domain) : point (f x) x ∈ openSlab T := ht x
  have hc (j) : Measurable (fun x => ENNReal.ofReal (curvatureSq G j (point (f x) x))) :=
    (continuous_curvatureSq sol j |>.comp_continuous hp he).measurable.ennreal_ofReal
  rw [← lintegral_finsetSum _ (fun j _ => hc j),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have hb := h sol (point (f x) x) (he x) (hu x)
  rw [point_time,spacePart_point] at hb
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun j _ => curvatureSq_nonneg G j _),
    ENNReal.ofReal_mul hC,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using
    ENNReal.ofReal_le_ofReal hb

theorem curvature_graph_bound {a M : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : 0 < a) (hM : 1 ≤ M) :
    ∃ d B : ℝ, 0 < d ∧ 1 ≤ B ∧
    ∀ {T R : ℝ} {C : ℕ → ℕ → ℝ} {G₀ v₀ : Domain → E}
      {G : Iteration.Field E} {U : Iteration.Field State},
      Uniform 4 T R C G₀ v₀ G U → 2*a < T/2 →
      (∀ t ∈ Icc (-(2*a)) (2*a), size (m+1) (U t) ≤ M) →
      ∀ f : Domain → ℝ, ContDiff ℝ 1 f → (∀ x, f x ∈ Icc (-a/2) (a/2)) →
      (∀ x, ‖fderiv ℝ f x‖ ≤ d) →
      (∑ j ∈ Finset.range (m+1), ∫⁻ x, ENNReal.ofReal (curvatureSq G j (point (f x) x))) ≤
        ENNReal.ofReal B := by
  obtain ⟨K,hK,hi⟩ := curvature_integral m M hm hM
  obtain ⟨d,B,hd,_,hb⟩ := graph_bound (p := m+1) (by omega) ha hM
  refine ⟨d,max 1 (K*B),hd,le_max_left _ _,?_⟩
  intro T R C G₀ v₀ G U sol hat hu f hf ht hdf
  have h₁ (x) : f x ∈ Ioo (-T) T := by
    obtain ⟨hl,hr⟩ := ht x
    constructor <;> linarith
  have h₂ (x) : size (m+1) (U (f x)) ≤ M := by
    obtain ⟨hl,hr⟩ := ht x
    exact hu _ ⟨by linarith,by linarith⟩
  refine (hi sol f hf.continuous h₁ h₂).trans ?_
  refine (mul_le_mul_right (hb sol hat hu f hf ht hdf).2.2 _).trans ?_
  rw [← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

end Curvature.Einstein.EndWaves
