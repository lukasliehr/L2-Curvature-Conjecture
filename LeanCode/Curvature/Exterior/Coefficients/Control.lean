import Curvature.Exterior.Coefficients.Control.Decay
import Curvature.Exterior.Coefficients.Labels
import Curvature.Exterior.Pullback.Estimate

/-!
# Spatial coefficient estimates on the full comparison tail

For `st:a16-exterior:coefficients`, take the lapse bound on the
larger buffer before returning to the original labels. The constants
are chosen before the input, the comparison family and the slice.
The same estimates apply on any subset of the closed inner buffer.
-/

open Filter Metric Set
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Coefficients

open Einstein (SpatialVector)
open GraphFields (centre_time)

variable {Λ K τ L : ℝ}

theorem control_at (m : ℕ) (H : ℝ) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L) :
    ∃ P : ℝ, 0 < P ∧ ∀ {p : Parameters} {η : ℝ} {f : Fields} {j₀ : ℕ}
      {M : ℝ} {C : ℕ → ℝ} {j : ℕ} {t : ℝ} {U : Set SpatialVector},
      p.K = K → p.Λ = Λ → Input p η f → Charts p η f j₀ τ M H C →
      (∀ i ≤ m+5, C i ≤ L) → j₀ ≤ j → t ∈ Icc 0 f.S → U ⊆ buffer (radius j) 3 →
      scaledNorm (radius j) U m (f.spatial t - 1) +
        ENNReal.ofReal (radius j) * scaledNorm (radius j) U m (f.k t) ≤
          ENNReal.ofReal (P * f.enlarged η j) ∧
      scaledNorm (radius j) U m (1 - f.lapse t) ≤ ENNReal.ofReal (P * (η^2 / radius j)) := by
  obtain ⟨L₁,h₁,hn⟩ := lapse_control H hΛ hK hτ hL
  obtain ⟨D,hD,hd⟩ := Pullback.estimate m hK hτ hL H h₁.le
  refine ⟨B m * D,mul_pos (B_pos m) (zero_lt_one.trans_le hD),?_⟩
  intro p η f j₀ M C j t U hp hp' d hcharts hc hj ht hs
  have hn' := hn hp hp' d hcharts (fun i hi => hc i (by omega)) j hj
  have hδ := (delta_mem d j).1
  have hb : 0 ≤ f.enlarged η j := add_nonneg (d.amplitude_nonneg _) hδ
  rw [mul_assoc (B m),mul_assoc (B m)]
  refine labels d ht j m (mul_nonneg (zero_le_one.trans hD) hb)
    (mul_nonneg (zero_le_one.trans hD) hδ) ?_ hs
  intro c hx
  obtain ⟨_,h₃,h₀⟩ := nested (radius_pos j).le
  obtain ⟨e,Y,hY⟩ := hcharts j hj c (h₀ (h₃ hx))
  exact hd e hY hp.le (graph_lapse hY hx hn') (centre_time j ht) hc

theorem control (m : ℕ) (H : ℝ) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L) :
    ∃ P : ℝ, 0 < P ∧ ∀ {p : Parameters} {η : ℝ} {f : Fields} {j₀ : ℕ}
      {M : ℝ} {C : ℕ → ℝ} {j : ℕ} {U : Set SpatialVector},
      p.K = K → p.Λ = Λ → Input p η f → Charts p η f j₀ τ M H C →
      (∀ i ≤ m+5, C i ≤ L) → j₀ ≤ j → U ⊆ buffer (radius j) 3 → Bounds f η j m U P := by
  obtain ⟨P,hP,h⟩ := control_at m H hΛ hK hτ hL
  refine ⟨P,hP,?_⟩
  intro p η f j₀ M C j U hp hp' d hcharts hc hj hs
  exact ⟨fun _ ht => (h hp hp' d hcharts hc hj ht hs).1,
    fun _ ht => (h hp hp' d hcharts hc hj ht hs).2⟩

end Curvature.Exterior.Coefficients
