import Curvature.Graph.Labels.Compact.Restriction

/-!
# Uniform ball bounds for label Hessians

For `st:fd030-3:labels` the restriction estimate in a smooth
chart gives the full ordered fourth norm. Hölder's inequality on
the larger coordinate ball supplies the second norm with exactly
the one-fourth power of its volume.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Labels

open WaveAtlas (Layout Selection CollarParameters)
open Weighted (LocalSobolev hessian Region vol)
open Weighted.Elliptic (JacobiData)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E) {δ : ℝ}

set_option synthInstance.maxHeartbeats 80000

private theorem larger_le (j : ↥S.chosen) {f : X → ℝ}
    (hf : LocalSobolev (extended S (some j)) 2 f) (β : ℝ) :
    (larger S (some j)).size β 2 (hessian (extended S (some j)) f) ≤
      (volume (ball (0:X) (5*p.r/4)) ^ (1/4:ℝ) + 1) *
        (9 * weakSize (extended S (some j)) 4 f (extended S (some j))) := by
  let U := extended S (some j)
  have he : (larger S (some j)).weighted β (hessian U f) = hessian U f := by
    funext x
    change (1:ℝ) ^ β • hessian U f x = _
    rw [Real.one_rpow,one_smul]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 4)
    hf.hessian_local.aestronglyMeasurable
  rw [vol,Measure.restrict_apply_univ,show 1/(2:ℝ≥0∞).toReal-1/(4:ℝ≥0∞).toReal = 1/4
    by norm_num,mul_comm] at h
  rw [Spaces.Patch.size,he,add_mul,one_mul]
  have hb := Compact.hessian_four hf
  exact add_le_add (h.trans (mul_le_mul_right hb _)) hb

variable [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]

theorem selected_hessian (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ j : ↥S.chosen, ∀ {g : BilinearField I Y} (hg : IsRiemannian I g)
      (u : D.core.XSpace δ) (v : Y → ℝ), v =ᵐ[Harmonic.volumeMeasure hg] D.core.reprX u →
      (larger S (some j)).size (1/2-δ) 2
        (hessian (extended S (some j)) (v ∘ (label S (some j)).symm)) ≤ C * ‖u‖ₑ := by
  choose C hC h using fun j : ↥S.chosen => compact_ball_restriction D.core hd
    (label_atlas S (some j)) (ball_target S j)
  let V := volume (ball (0:X) (5*p.r/4)) ^ (1/4:ℝ)
  have hV : V < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  have hF := Weighted.Elliptic.finite_iSup hC
  refine ⟨(V+1)*(9*(⨆ j, C j)),by finiteness,fun j {g} hg u v he => ?_⟩
  have hl := local_in_chart D.core hg u he (label_atlas S (some j)) (extended_target S (some j))
  refine (larger_le S j hl _).trans ?_
  rw [mul_assoc (V+1),mul_assoc 9]
  exact mul_le_mul_right (mul_le_mul_right
    ((h j hg u v he).2.trans (mul_le_mul_left (le_iSup C j) _)) _) _

end Curvature.Graph.Labels
