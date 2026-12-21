import Curvature.Weighted.ChartSubstitution
import Curvature.Harmonic.Exterior.Low.Arrays

/-!
# Weighted classical arrays on an open set

For `st:fd204-1:tensor-weights`, compare the multi-index norm
to the ordered norm on the given domain, using the actual
classical differential and Hessian there.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.TensorWeights
open Extension.Ball.Density (D₁ D₂)
open Harmonic.ExteriorChart (ordered_classical first_smooth first_first)
open Harmonic.LimitNotation (classicalArray)
open RicciCoordinates (Mat)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {f : X → E}

theorem ordered_iff (hf : ContDiffOn ℝ ∞ f Ω) :
    MemWeighted Ω s δ f ↔ orderedAt weight Ω s δ f ^ 2 < ⊤ := by
  have hl := classical_localSobolev (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl s))
  obtain ⟨hl',hu⟩ := ordered_weight_comparison hl δ
  simp only [ENNReal.pow_lt_top_iff,OfNat.ofNat_ne_zero,or_false]
  exact ⟨fun h => hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2),
    fun h => ⟨hl,hl'.trans_lt h⟩⟩

private theorem slot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : ContDiffOn ℝ ∞ f Ω) (j : ℕ) (u : X → F)
    (h : ∀ x ∈ Ω, ‖classicalArray j f x‖ = ‖u x‖) (m : ℝ) :
    eLpNorm (fun x => weight x ^ m • ordered Ω j f x) 2 (vol Ω) =
      eLpNorm (fun x => weight x ^ m • u x) 2 (vol Ω) := by
  apply eLpNorm_congr_norm_ae
  filter_upwards [ordered_classical hf j,ae_restrict_mem Ω.isOpen.measurableSet] with x he hx
  rw [norm_smul,norm_smul,he,h x hx]

theorem metric_raw (hf : ContDiffOn ℝ ∞ f Ω) :
    MemWeighted Ω 2 (-1/2) f ↔
      eLpNorm (fun x => (weight x)⁻¹ • f x) 2 (vol Ω) < ⊤ ∧
      eLpNorm (D₁ f) 2 (vol Ω) < ⊤ ∧
      eLpNorm (weight • D₂ f) 2 (vol Ω) < ⊤ := by
  have h₀ := slot hf 0 f (fun x _ => Harmonic.LimitNotation.classicalArray_zero _ _) (-1)
  have h₁ := slot hf 1 (D₁ f) (fun x _ => Harmonic.Finish.classical_first _ _) 0
  have h₂ := slot hf 2 (D₂ f) (fun x hx =>
    Harmonic.Finish.classical_second _ (hf.contDiffAt (Ω.isOpen.mem_nhds hx))) 1
  rw [ordered_iff hf,orderedAt,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero,
    Fin.sum_univ_three]
  norm_num at h₀ h₁ h₂ ⊢
  erw [h₀,h₁,h₂]
  simp only [Real.rpow_neg_one,and_assoc]
  rfl

theorem metric_iff {G : X → Mat 3} (h : ContDiffOn ℝ ∞ G Ω) :
    MemWeighted Ω 2 (-1/2) (G-1) ↔
      eLpNorm (fun x => (weight x)⁻¹ • (G x - 1)) 2 (vol Ω) < ⊤ ∧
      eLpNorm (D₁ G) 2 (vol Ω) < ⊤ ∧
      eLpNorm (weight • D₂ G) 2 (vol Ω) < ⊤ := by
  have hf : ContDiffOn ℝ ∞ (G-1) Ω := h.sub contDiffOn_const
  rw [metric_raw hf,Harmonic.Finish.D₁_sub_one,Harmonic.Finish.D₂_sub_one]
  rfl

theorem second_iff (hf : ContDiffOn ℝ ∞ f Ω) :
    MemWeighted Ω 1 (-3/2) f ↔ eLpNorm f 2 (vol Ω) < ⊤ ∧
      eLpNorm (weight • D₁ f) 2 (vol Ω) < ⊤ := by
  have h₀ := slot hf 0 f (fun x _ => Harmonic.LimitNotation.classicalArray_zero _ _) 0
  have h₁ := slot hf 1 (D₁ f) (fun x _ => Harmonic.Finish.classical_first _ _) 1
  rw [ordered_iff hf,orderedAt,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero,
    Fin.sum_univ_two]
  norm_num at h₀ h₁ ⊢
  erw [h₀,h₁]
  rfl

end Curvature.Weighted.TensorWeights
