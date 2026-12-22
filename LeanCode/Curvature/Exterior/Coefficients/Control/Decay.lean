import Curvature.Exterior.Coefficients.Family
import Curvature.Exterior.Coefficients.Lapse
import Curvature.Exterior.GraphFields
import Curvature.Exterior.LapseSize

/-!
# Pointwise decay on a tail with buffered graphs

For `st:a16-exterior:coefficients`, use the order-zero estimate
for the physical second form at every centre. Its common decay
coefficient gives one lapse constant for the entire dyadic tail.
Neither bound requires a continuous choice of comparisons.
-/

open Filter Metric Set
noncomputable section

namespace Curvature.Exterior.Coefficients

variable {Λ K τ L : ℝ}

theorem physical_decay (H : ℝ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {p : Parameters} {η : ℝ} {f : Fields} {j₀ : ℕ}
      {M : ℝ} {C : ℕ → ℝ}, p.K = K → Input p η f → Charts p η f j₀ τ M H C →
      (∀ i ≤ 2, C i ≤ L) → LapseSize.Decay f η L₀ j₀ := by
  obtain ⟨B,hB,h⟩ := GraphFields.physical H hL hτ
  refine ⟨16*B*(K+1),by positivity,?_⟩
  intro p η f j₀ M C hp d hcharts hc j hj t ht x hx
  obtain ⟨e,Y,hY⟩ := hcharts j hj x hx
  rw [← hp]
  exact (h e hY ht hc).trans (decay d j hB.le)

theorem lapse_control (H : ℝ) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ {p : Parameters} {η : ℝ} {f : Fields} {j₀ : ℕ}
      {M : ℝ} {C : ℕ → ℝ}, p.K = K → p.Λ = Λ → Input p η f → Charts p η f j₀ τ M H C →
      (∀ i ≤ 2, C i ≤ L) → ∀ j ≥ j₀, ∀ t ∈ Icc 0 f.S, ∀ x ∈ buffer (radius j) 1,
        0 ≤ 1 - f.lapse t x ∧ 1 - f.lapse t x ≤ L₁ * (η^2 / radius j) := by
  obtain ⟨L₀,_,h⟩ := physical_decay H hK hτ hL
  refine ⟨LapseSize.constant Λ K L₀,LapseSize.constant_pos (GreenLapse.constant_pos hΛ) hK L₀,?_⟩
  intro p η f j₀ M C hp hΛ' d hcharts hc
  rw [← hp,← hΛ']
  exact (d.lapse_size (h hp d hcharts hc)).2

end Curvature.Exterior.Coefficients
