import Curvature.ScalarRegion.Sections.Trace

/-!
# Ball norms and traces on closed optical sections

Lemma 124.4 (`st:a2-regional-fill:sections`). The spatial coordinates
identify the slice chart with Euclidean space and the metric with G.
The two global comparisons for the plane trace are both imposed on
that same metric. The constant depends only on the lower radius and
the comparison, independently of the real target dimension.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.ScalarRegion.Sections
open Harmonic (X)
open Sobolev (classicalGradient)
open SpatialCap (Comparable)
open Curvature.Optical.Lapse (area)

local notation "S" => 𝓘(ℝ,X)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : X → Chart.Form X} {v : X → E}
    {r₀ r Λ : ℝ} {W : Set X}

def constant (r₀ Λ : ℝ) :=
  max (interiorConstant Λ) (traceConstant Λ) * extensionConstant r₀ Λ

theorem constant_pos (hr₀ : 0 < r₀) (hΛ : 1 ≤ Λ) : 0 < constant r₀ Λ := by
  have hp := zero_lt_one.trans_le hΛ
  exact mul_pos (lt_max_of_lt_left (mul_pos (Real.rpow_pos_of_pos hp _) sobolev_pos))
    (extensionConstant_pos hr₀ hΛ)

theorem ball_norm (hr₀ : 0 < r₀) (hΛ : 1 ≤ Λ) (hr : r₀ ≤ r) (hW : IsOpen W)
    (hB : closedBall (0:X) r ⊆ W) (hv : ContDiffOn ℝ ∞ v W)
    (hs : ∀ x ∈ ball (0:X) r, ∀ u w, G x u w = G x w u)
    (hc : ∀ x ∈ ball (0:X) r, Comparable Λ (G x)) (hG : ContinuousOn G (ball (0:X) r)) :
    eLpNorm v 6 ((MetricNorm.measure G).restrict (ball (0:X) r)) +
      Lorentz.two ((MetricNorm.measure G).restrict (ball (0:X) r)) v 6 ≤
      ENNReal.ofReal (constant r₀ Λ) * MetricNorm.size G (ball 0 r) v (fderiv ℝ v) := by
  obtain ⟨F,hF,hk,he,hb⟩ := extend hr₀ hΛ hr hW hB hv hs hc hG
  have ha : F =ᵐ[(MetricNorm.measure G).restrict (ball (0:X) r)] v :=
    (ae_restrict_mem measurableSet_ball).mono fun _ hx => he (ball_subset_closedBall hx)
  rw [← eLpNorm_congr_ae ha,← Lorentz.two_congr (ha.mono fun _ h => congrArg nnnorm h),
    constant,ENNReal.ofReal_mul' (extensionConstant_pos hr₀ hΛ).le,mul_assoc]
  exact (compact_norms hΛ measurableSet_ball hs hc hF hk).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hb)

theorem section_norm (y : X ≃ₘ^∞⟮S,S⟯ X) (hr₀ : 0 < r₀) (hΛ : 1 ≤ Λ)
    (hr : r₀ ≤ r) (hW : IsOpen W) (hB : closedBall (0:X) r ⊆ W)
    (hv : ContDiffOn ℝ ∞ v W) (hs : ∀ x u w, G x u w = G x w u)
    (hc : ∀ x, Comparable Λ (G x)) (hG : Continuous G)
    (hy : ∀ u, Comparable Λ (pullForm (fderiv ℝ y.symm u) (G (y.symm u)))) (v₀ : ℝ) :
    eLpNorm v 4 ((area y G v₀).restrict (closedBall (0:X) r)) ≤
      ENNReal.ofReal (constant r₀ Λ) * MetricNorm.size G (ball 0 r) v (fderiv ℝ v) := by
  obtain ⟨F,hF,hk,he,hb⟩ := extend hr₀ hΛ hr hW hB hv
    (fun x _ => hs x) (fun x _ => hc x) hG.continuousOn
  have ha : F =ᵐ[(area y G v₀).restrict (closedBall (0:X) r)] v :=
    (ae_restrict_mem measurableSet_closedBall).mono fun _ hx => he hx
  rw [← eLpNorm_congr_ae ha,constant,
    ENNReal.ofReal_mul' (extensionConstant_pos hr₀ hΛ).le,mul_assoc]
  exact (eLpNorm_mono_measure F Measure.restrict_le_self).trans
    ((trace y hΛ hs hc hy hF hk v₀).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_max_right _ _)) hb))

end Curvature.ScalarRegion.Sections
