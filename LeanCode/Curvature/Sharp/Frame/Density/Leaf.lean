import Curvature.Heat.Setting.Metric
import Curvature.Sharp.Setting.Basic

/-!
# Comparing plane and slab measures

For Definition 23.29 and the first assertion of Proposition 23.30
use both measure comparisons on all extended norms. No integrability
or measurability of a representative is needed for these inequalities.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff
noncomputable section

namespace Curvature.Sharp.Frame

open Heat.Plane (Comparable)
variable {K T : ℝ} {E : Type*} [NormedAddCommGroup E]

section General
variable {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {ρ : Y → ℝ} (hK : 0 < K)
    (hρ : ∀ᵐ x ∂μ, K⁻¹ ≤ ρ x ∧ ρ x ≤ K)

def densityMeasure (μ : Measure Y) (ρ : Y → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (ρ x)

include hK hρ

omit hK in
theorem measure_bounds :
    ENNReal.ofReal (K⁻¹) • μ ≤ densityMeasure μ ρ ∧
      densityMeasure μ ρ ≤ ENNReal.ofReal K • μ := by
  rw [← withDensity_const,← withDensity_const]
  exact ⟨withDensity_mono (hρ.mono fun _ h => ENNReal.ofReal_le_ofReal h.1),
    withDensity_mono (hρ.mono fun _ h => ENNReal.ofReal_le_ofReal h.2)⟩

theorem both_measures :
    densityMeasure μ ρ ≤ ENNReal.ofReal K • μ ∧
      μ ≤ ENNReal.ofReal K • densityMeasure μ ρ := by
  obtain ⟨hl,hu⟩ := measure_bounds hρ
  refine ⟨hu,?_⟩
  have hh : ENNReal.ofReal K • (ENNReal.ofReal (K⁻¹) • μ) ≤
      ENNReal.ofReal K • densityMeasure μ ρ := by
    intro s
    exact mul_le_mul_right (hl s) (ENNReal.ofReal K)
  rw [smul_smul,ENNReal.ofReal_inv_of_pos hK,ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top,one_smul] at hh
  exact hh

theorem norm_bounds (f : Y → E) (p : ℝ≥0∞) :
    eLpNorm f p (densityMeasure μ ρ) ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p μ ∧
    eLpNorm f p μ ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p (densityMeasure μ ρ) := by
  obtain ⟨hl,hu⟩ := both_measures hK hρ
  have he : ENNReal.ofReal (K ^ (1/p.toReal)) = ENNReal.ofReal K ^ (1 / p).toReal := by
    rw [ENNReal.ofReal_rpow_of_pos hK,ENNReal.toReal_div,ENNReal.toReal_one]
  rw [he]
  exact ⟨eLpNorm_le_of_measure_le_smul hl,eLpNorm_le_of_measure_le_smul hu⟩

theorem top_eq (f : Y → E) : eLpNorm f ⊤ (densityMeasure μ ρ) = eLpNorm f ⊤ μ := by
  have hh := norm_bounds hK hρ f ⊤
  simp only [ENNReal.toReal_top,div_zero,Real.rpow_zero,ENNReal.ofReal_one,one_mul] at hh
  exact le_antisymm hh.1 hh.2

end General

theorem leaf_norm (P : Comparable K) (f : X → E) (p : ℝ≥0∞) :
    eLpNorm f p P.μ ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p volume ∧
    eLpNorm f p volume ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p P.μ :=
  norm_bounds P.pos (.of_forall P.density) f p

theorem leaf_two (P : Comparable K) (f : X → E) :
    eLpNorm f 2 P.μ ≤ ENNReal.ofReal (√K) * eLpNorm f 2 volume ∧
    eLpNorm f 2 volume ≤ ENNReal.ofReal (√K) * eLpNorm f 2 P.μ := by
  simpa only [ENNReal.toReal_ofNat,Real.sqrt_eq_rpow] using leaf_norm P f 2

theorem leaf_top (P : Comparable K) (f : X → E) : eLpNorm f ⊤ P.μ = eLpNorm f ⊤ volume :=
  top_eq P.pos (.of_forall P.density) f

def slabMeasure (T : ℝ) (P : ℝ → Comparable K) :=
  densityMeasure (slab T) (fun z => (P z.1).ρ z.2)

theorem slab_norm (P : ℝ → Comparable K) (f : ℝ × X → E) (p : ℝ≥0∞) :
    eLpNorm f p (slabMeasure T P) ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p (slab T) ∧
    eLpNorm f p (slab T) ≤ ENNReal.ofReal (K ^ (1/p.toReal)) * eLpNorm f p (slabMeasure T P) :=
  norm_bounds (P 0).pos (ρ := fun z : ℝ × X => (P z.1).ρ z.2)
    (.of_forall fun z => (P z.1).density z.2) f p

theorem slab_top (P : ℝ → Comparable K) (f : ℝ × X → E) :
    eLpNorm f ⊤ (slabMeasure T P) = eLpNorm f ⊤ (slab T) :=
  top_eq (P 0).pos (ρ := fun z : ℝ × X => (P z.1).ρ z.2)
    (.of_forall fun z => (P z.1).density z.2) f

end Curvature.Sharp.Frame
