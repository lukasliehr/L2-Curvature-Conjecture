import Curvature.ScalarRegion.MetricNorm
import Curvature.Extension.Ball.Density.SmoothBounds
import Curvature.Sobolev.ThreeSmooth
import Curvature.Bel.Extension

/-!
# Compact extension with the value fixed on the closed ball

Lemma 124.4 (`st:a2-regional-fill:sections`). Extend the given smooth
germ first. The radial reflection estimate uses only values and first
derivatives inside the ball. Its continuous representative keeps the
value pointwise also on the sphere.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.ScalarRegion.Sections
open Harmonic (X)
open Sobolev (axis classicalGradient)
open SpatialCap (Comparable)
open Extension.Ball.Density

abbrev cutoff := Cutoff.standard 3

def extensionConstant (r₀ Λ : ℝ) := cutoff.M₁ r₀ 2 * Λ^(5/4:ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : X → Chart.Form X} {v : X → E}
    {r₀ r Λ : ℝ} {W : Set X}

theorem extensionConstant_pos (hr₀ : 0 < r₀) (hΛ : 1 ≤ Λ) : 0 < extensionConstant r₀ Λ := by
  have hp := zero_lt_one.trans_le hΛ
  have hm : 0 < cutoff.M₁ r₀ 2 := cutoff.bound_pos hr₀ 1 2
  exact mul_pos hm (by positivity)

theorem extension_mono (hr₀ : 0 < r₀) (hr : r₀ ≤ r) : cutoff.M₁ r 2 ≤ cutoff.M₁ r₀ 2 := by
  have hh := distortion_pos 3 2
  unfold Cutoff.M₁
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_left cutoff.A₁_nonneg hr₀ hr) _) (by positivity)) _

omit [FiniteDimensional ℝ E] in
theorem gradient_eq (v : X → E) (x : X) :
    MetricNorm.euclideanLength (fderiv ℝ v x) = ‖classicalGradient v x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (classicalGradient v x)),Sobolev.gradient_norm_sq]
  rfl

theorem extend (hr₀ : 0 < r₀) (hΛ : 1 ≤ Λ) (hr : r₀ ≤ r) (hW : IsOpen W)
    (hB : closedBall (0:X) r ⊆ W) (hv : ContDiffOn ℝ ∞ v W)
    (hs : ∀ x ∈ ball (0:X) r, ∀ u w, G x u w = G x w u)
    (hc : ∀ x ∈ ball (0:X) r, Comparable Λ (G x)) (hG : ContinuousOn G (ball (0:X) r)) :
    ∃ F : X → E, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ EqOn F v (closedBall (0:X) r) ∧
      eLpNorm (classicalGradient F) 2 volume ≤ ENNReal.ofReal (extensionConstant r₀ Λ) *
        MetricNorm.size G (ball 0 r) v (fderiv ℝ v) := by
  let A := ball (0:X) r
  let K := closedBall (0:X) r
  have hk : K ⊆ W ∩ W := fun _ hx => ⟨hB hx,hB hx⟩
  obtain ⟨V,u,ho,hk',_,hu,he⟩ := Bel.compact_extension hW (isCompact_closedBall _ _) hk
    (G := v) (fun _ hx => ⟨W,hW,hB hx,Subset.rfl,v,hv,fun _ _ => rfl⟩)
  have he' : EqOn u v K := fun _ h => he ⟨hk' h,hB h⟩
  let F := cutoff.extend 0 r u
  have hp := hr₀.trans_le hr
  refine ⟨F,cutoff.extend_C1 hp (fun _ _ => hu.contDiffAt),
    cutoff.extend_compact hp _ _,(cutoff.agrees _ _ _).trans he',?_⟩
  have h₁ : EqOn (classicalGradient u) (classicalGradient v) A := by
    intro x hx
    have hh := he.eventuallyEq_of_mem ((ho.inter hW).mem_nhds
      ⟨hk' (ball_subset_closedBall hx),hB (ball_subset_closedBall hx)⟩)
    simp only [Sobolev.classicalGradient,hh.fderiv_eq (𝕜 := ℝ)]
  have heq : MetricNorm.euclideanSize A u (fderiv ℝ u) =
      MetricNorm.euclideanSize A v (fderiv ℝ v) := by
    simp only [MetricNorm.euclideanSize, gradient_eq,eLpNorm_norm]
    have ha := ae_restrict_mem (μ := (volume : Measure X)) (show MeasurableSet A from measurableSet_ball)
    rw [eLpNorm_congr_ae (ha.mono fun _ hx => he' (ball_subset_closedBall hx)),
      eLpNorm_congr_ae (ha.mono fun _ hx => h₁ hx)]
  have hu' := cutoff.smooth_bound (c := (0 : X)) hp (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (by finiteness) hu (by decide : 1 ≤ 2)
  have hext : eLpNorm (classicalGradient F) 2 volume ≤
      ENNReal.ofReal (cutoff.M₁ r 2) * MetricNorm.euclideanSize A u (fderiv ℝ u) := by
    simp only [MetricNorm.euclideanSize,gradient_eq,eLpNorm_norm]
    have hu'' : eLpNorm F 2 volume + eLpNorm (classicalGradient F) 2 volume ≤
        ENNReal.ofReal (cutoff.M₁ r 2) *
          (eLpNorm u 2 (volume.restrict A) + eLpNorm (classicalGradient u) 2 (volume.restrict A)) := by
      simpa only [orderedSize,TopologicalSpace.Opens.coe_top,Measure.restrict_univ,le_refl,
        if_true,show ¬ 2 ≤ (1:ℕ) by decide,if_false,add_zero] using! hu'
    exact (le_add_self).trans hu''
  have ha := ae_restrict_mem (μ := (volume : Measure X)) (show MeasurableSet A from measurableSet_ball)
  have hn := (MetricNorm.comparison hΛ measurableSet_ball (ha.mono hs)
    (ha.mono hc) (hG.aestronglyMeasurable measurableSet_ball) v (fderiv ℝ v)).2
  rw [heq] at hext
  rw [extensionConstant,ENNReal.ofReal_mul
    (show 0 ≤ cutoff.M₁ r₀ 2 from (cutoff.bound_pos hr₀ 1 2).le),mul_assoc]
  exact hext.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (extension_mono hr₀ hr)) hn)

end Curvature.ScalarRegion.Sections
