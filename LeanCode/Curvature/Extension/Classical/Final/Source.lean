import Curvature.Extension.Classical.Final.Source.Dilation
import Curvature.Extension.Classical.Final.Source.Exterior

/-!
# One rescaled exterior source

The source estimate in Theorem 42.12, `repair:classical-extension:theorem`
(part08.tex, lines 1314–1349). The same constant and source representative
work at every scale. The displayed real norms are taken only after the
extended-norm estimates give finiteness.
-/

open Filter MeasureTheory Metric Set
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Extension.Classical.Final

open Weighted Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

private theorem finite_source {f : X → SourceValue} {C : ℝ} (hf : AEStronglyMeasurable f volume)
    (h : eLpNorm f 1 volume ≤ ENNReal.ofReal C) : Integrable f :=
  memLp_one_iff_integrable.mp ⟨hf, h.trans_lt ENNReal.ofReal_lt_top⟩

private theorem finite_scaled {f : X → SourceValue} {C : ℝ} (hf : AEStronglyMeasurable f volume)
    (hc : 0 ≤ C) (h : eLpNorm f 1 volume +
      eLpNorm f 2 (volume.restrict (shellG : Set X)) ≤ ENNReal.ofReal C) :
    Integrable f ∧ lpNorm f 1 volume + lpNorm f 2 (volume.restrict (shellG : Set X)) ≤ C := by
  have ht := ENNReal.add_lt_top.mp (h.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨finite_source hf (le_self_add.trans h), ?_⟩
  rw [← toReal_eLpNorm hf, ← toReal_eLpNorm hf.restrict, ← ENNReal.toReal_add ht.1.ne ht.2.ne]
  exact ENNReal.toReal_le_of_le_ofReal hc h

theorem source_bounds (C : ℝ) (hC : 0 ≤ C) :
    ∃ Bstar : ℝ, 1 ≤ Bstar ∧ ∀ {d : Data} {c : Choices} {z : Correction} {f : X → SourceValue},
      d.δ.toReal ≤ 1 → ‖z‖ ≤ C * d.δ.toReal →
      pair z (d.seedClass c) ∈ ball (0 : Input) τ → Phi (pair z (d.seedClass c)) = 0 →
      RepresentsY (F (pair z (d.seedClass c))) f →
      Integrable f ∧ ∀ R : ℝ, 4 ≤ R → Integrable (rescaleSource R f) ∧
        lpNorm (rescaleSource R f) 1 volume +
          lpNorm (rescaleSource R f) 2 (volume.restrict (shellG : Set X)) ≤ Bstar * d.δ.toReal / R := by
  obtain ⟨B, hB, h⟩ := source_enhanced C hC
  let Bstar := max 1 (shellFactor * B)
  have hBstar : 1 ≤ Bstar := le_max_left _ _
  refine ⟨Bstar, hBstar, fun {d c z f} hd hz hy he hr => ?_⟩
  obtain ⟨hf, hf'⟩ := h hd hz hy he hr
  refine ⟨finite_source hf (le_self_add.trans hf'), fun R hR => ?_⟩
  have hp : 0 < R := by linarith
  have hS : 0 < shellFactor := zero_lt_one.trans_le shellFactor_ge
  have hB₀ : 0 ≤ Bstar := zero_le_one.trans hBstar
  apply finite_scaled (measurable_rescale hp hf) (by positivity)
  refine (rescale_estimate hp f).trans ((mul_le_mul_right hf' _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = shellFactor * B * d.δ.toReal / R := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg) hp.le

end Curvature.Extension.Classical.Final
