import Curvature.Sequence.ChartSobolev.Disk
import Curvature.Green.Comparison.Norm
import Curvature.Measure.Dilation

/-!
# Transferring norms between the disk and the chart patch

For `st:fd189-1:chart-sobolev` use the upper density for the output
and the inverse lower density for the two input sizes. Complete the
manifold volume only after making the restricted comparison.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Sequence.CoverChart
open Harmonic (X volumeMeasure)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {p : M} {r : ℝ}
    (c : CoverChart hg p r)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def diskVolume := (Coarea.weightedVolume b₀ c.chart g).restrict disk

section
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem disk_subset : disk ⊆ c.y.target :=
  (ball_subset_ball (by norm_num : (2:ℝ) ≤ 24)).trans (ball_subset_closedBall.trans c.target)

theorem disk_comparison : ∃ L, Green.Comparison g c.y (c.patch 2) L := by
  let m := (r * √(1-δ))^2
  let a := (r * scale)^2
  let L := max 1 (max m⁻¹ a)
  have hr := c.radius.1
  have hm : 0 < m := sq_pos_of_pos (mul_pos hr (Real.sqrt_pos.mpr (sub_pos.mpr delta_lt)))
  have hL : 1 ≤ L := le_max_left _ _
  have hs : L⁻¹ ≤ m := (inv_le_comm₀ (one_pos.trans_le hL) hm).mpr
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨L,fun _ hx => hx.1,hL,?_⟩
  rw [c.image_patch (by norm_num)]
  intro y hy v
  have h := c.metric (ball_subset_ball (by norm_num : (2:ℝ) ≤ 24) hy) v
  exact ⟨(mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (sq_nonneg _))⟩

theorem disk_measure_bounds :
    c.diskVolume ≤ ENNReal.ofReal (upper * r^3) • diskMeasure ∧
      diskMeasure ≤ ENNReal.ofReal (lower * r^3)⁻¹ • c.diskVolume := by
  have hr := c.radius.1
  have hp := mul_pos lower_pos (pow_pos hr 3)
  let d := (MetricCoordinates.fromAtlas c.chart).density b₀ g
  have he (x) (hx : x ∈ disk) : lower * r^3 ≤ d x ∧ d x ≤ upper * r^3 := by
    rw [show d x = c.density x from Harmonic.density_eq_sqrt_det hg c.chart (c.disk_subset hx)]
    exact c.density_bounds (ball_subset_ball (by norm_num : (2:ℝ) ≤ 24) hx)
  have huv : c.diskVolume = diskMeasure.withDensity (fun x => ENNReal.ofReal (d x)) := by
    rw [diskVolume,Coarea.weightedVolume,restrict_withDensity',
      Measure.restrict_restrict_of_subset c.disk_subset]
    rfl
  rw [huv]
  constructor
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using ENNReal.ofReal_le_ofReal (he x hx).2
  · have hh : ENNReal.ofReal (lower*r^3) • diskMeasure ≤
        diskMeasure.withDensity (fun x => ENNReal.ofReal (d x)) := by
      rw [← withDensity_const]
      apply withDensity_mono
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using ENNReal.ofReal_le_ofReal (he x hx).1
    have H := smul_le_smul_left (ENNReal.ofReal (lower*r^3)⁻¹) hh
    rw [ENNReal.ofReal_inv_of_pos hp]
    rwa [ENNReal.ofReal_inv_of_pos hp,← mul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,one_smul] at H

end

theorem disk_norm {u : M → ℝ} (hu : Continuous u) (q : ℝ≥0∞) :
    hg.scalarLp b₀ q (c.patch 2) u = eLpNorm (u ∘ c.y.symm) q c.diskVolume := by
  obtain ⟨L,hL⟩ := c.disk_comparison
  have he := hL.pullback hg c.chart u q
  rw [c.image_patch (by norm_num)] at he
  exact (eLpNorm_comp_measurePreserving hu.aestronglyMeasurable
    (restriction_from_completion (c.isOpen_patch 2).measurableSet (volumeMeasure hg))).trans he

def up (r : ℝ) (q : ℝ≥0∞) :=
  ENNReal.ofReal (upper * r^3) ^ (1 / q).toReal

def down (r : ℝ) (q : ℝ≥0∞) :=
  ENNReal.ofReal (lower * r^3)⁻¹ ^ (1 / q).toReal

theorem smaller_ball {u : M → ℝ} (hu : Continuous u) (q : ℝ≥0∞) :
    hg.scalarLp b₀ q (hg.spatialBall p r) u ≤ up r q * eLpNorm (u ∘ c.y.symm) q diskMeasure := by
  have h₁ : hg.scalarLp b₀ q (hg.spatialBall p r) u ≤ hg.scalarLp b₀ q (c.patch 2) u :=
    eLpNorm_mono_measure u (Measure.restrict_mono c.at_two.1 le_rfl)
  rw [c.disk_norm hu] at h₁
  exact h₁.trans ((eLpNorm_mono_measure _ c.disk_measure_bounds.1).trans
    (eLpNorm_smul_measure_le _ _ _ _))

theorem larger_ball {u : M → ℝ} (hu : Continuous u) (q : ℝ≥0∞) :
    eLpNorm (u ∘ c.y.symm) q diskMeasure ≤
      down r q * hg.scalarLp b₀ q (hg.spatialBall p (4*r)) u := by
  have h₁ : hg.scalarLp b₀ q (c.patch 2) u ≤ hg.scalarLp b₀ q (hg.spatialBall p (4*r)) u :=
    eLpNorm_mono_measure u (Measure.restrict_mono c.at_two.2 le_rfl)
  rw [c.disk_norm hu] at h₁
  exact (eLpNorm_mono_measure _ c.disk_measure_bounds.2).trans
    ((eLpNorm_smul_measure_le _ _ _ _).trans (mul_le_mul_right h₁ _))

end Curvature.Sequence.CoverChart
