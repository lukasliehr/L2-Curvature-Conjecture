import Curvature.Introduction.Development.WindowMetric
import Curvature.Green.Comparison.Norm

/-!
# Restricting the chart and transporting a scalar majorant

For `st:fd208-1:end-curvature`, cut the chart down to the actual
exterior before comparing norms. This keeps both the geometric and
the coordinate integrals on the requested sets.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Development.EndCurvature
open Harmonic (X volumeMeasure)
open Weighted (exterior vol)
open Green (endTail)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {R r : ℝ}

def tailChart (c : EndChart M) (R : ℝ) :=
  (c.chart.symm.restrOpen (exterior (2 * R)) (exterior (2 * R)).isOpen).symm

theorem tail_properties (c : EndChart M) (hr : 2 ≤ r) (hR : r ≤ R)
    (hc : ∀ y ∈ exterior r, ∀ v : X,
      (1 - 1/4) ^ 2 * ‖v‖ ^ 2 ≤ Atlas.coefficients c.chart g y v v ∧
      Atlas.coefficients c.chart g y v v ≤ (1 + 1/4) ^ 2 * ‖v‖ ^ 2) :
    tailChart c R ∈ maximalAtlas I ∞ M ∧ (tailChart c R).target = (exterior (2 * R) : Set X) ∧
      Harmonic.Comparison g (tailChart c R) 2 := by
  have hs : (exterior (2 * R) : Set X) ⊆ c.chart.target := by
    rw [c.target]
    exact fun _ hy => lt_trans (by linarith : 1 < 2 * R) hy
  have ht : (tailChart c R).target = (exterior (2 * R) : Set X) := inter_eq_right.mpr hs
  refine ⟨?_, ht, ?_⟩
  · apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    exact ⟨(contMDiffOn_of_mem_maximalAtlas c.atlas).mono (fun _ hx => hx.1),
      (contMDiffOn_symm_of_mem_maximalAtlas c.atlas).mono (fun _ hx => hx.1)⟩
  · intro y hy v
    obtain ⟨hl,hu⟩ := hc y (lt_trans (by linarith : r < 2 * R) (ht.le hy)) v
    exact ⟨(mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)⁻¹ ≤ (1 - 1/4) ^ 2)
      (sq_nonneg _)).trans hl, hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩

def volumeFactor : ℝ := 2 ^ (3/4:ℝ)

theorem volumeFactor_pos : 0 < volumeFactor := by unfold volumeFactor; positivity

theorem transfer [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (ht : χ.target = (exterior R : Set X)) (hc : Harmonic.Comparison g χ 2)
    {V : Type*} [NormedAddCommGroup V] {f : M → ℝ} {a : X → V} {C B : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x ∈ χ.target, ‖f (χ.symm x)‖ ≤ C * ‖a x‖)
    (ha : eLpNorm a 2 (vol (exterior R)) ≤ ENNReal.ofReal B) :
    eLpNorm f 2 ((volumeMeasure hg).restrict χ.source) ≤
      ENNReal.ofReal (volumeFactor * (C * B)) := by
  have he : Green.Comparison g χ χ.source 2 :=
    ⟨Subset.rfl, by norm_num, fun x hx => hc _ (χ.image_source_eq_target.le hx)⟩
  have hh := (he.scalar hg hχ χ.open_source.measurableSet.nullMeasurableSet f 2).1
  rw [χ.image_source_eq_target, ht, show 3 / (2 * (2:ℝ≥0∞).toReal) = 3/4 by norm_num] at hh
  rw [ENNReal.ofReal_mul volumeFactor_pos.le, ENNReal.ofReal_mul hC]
  refine hh.trans (mul_le_mul_right ?_ _)
  have he' : ∀ᵐ x ∂vol (exterior R), ‖(f ∘ χ.symm) x‖ ≤ C * ‖a x‖ :=
    (ae_restrict_mem (exterior R).isOpen.measurableSet).mono fun x hx => hf x (ht.ge hx)
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he' 2).trans (mul_le_mul_right ha _)

end Curvature.Development.EndCurvature
