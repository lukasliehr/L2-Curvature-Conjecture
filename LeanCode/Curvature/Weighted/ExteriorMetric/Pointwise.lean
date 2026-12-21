import Curvature.Weighted.ExteriorMetric.Dilation
import Curvature.Weighted.ExteriorMetric.Geometry
import Curvature.Sobolev.Ball.Bounds

/-!
# Pointwise decay on the whole exterior

Lemma `st:fm208-1:exterior-metric`, first assertion. The ball constant
and the multiplicity factor √2 are independent of the exterior radius
and the dimension of the array.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.ExteriorMetric

open Extension.Ball.Density (D₁ D₂ OrderedData continuousAt_D₁ continuousAt_D₂)
open Harmonic.Finish (h2 h2_toReal_eq_Q)
open Sobolev.Ball (region)

private theorem mem_two {E : Type*} [NormedAddCommGroup E] {u : X → E} {c : X}
    (hu : ContinuousOn u (closedBall c 1)) : MemLp u 2 (vol (region c 1)) :=
  (Sobolev.memLp_two_of_continuousOn (μ := volume) hu Subset.rfl (isCompact_closedBall _ _)).mono_measure
    (Measure.restrict_mono_set _ ball_subset_closedBall)

private def ballConstant : ℝ :=
  max 1 ((Sobolev.embeddingConstant 3 2).toReal * Sobolev.Ball.A 1)

private theorem ballConstant_pos : 0 < ballConstant :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The same constant works for every finite-dimensional Euclidean target. -/
def constant : ℝ := 8 * √2 * ballConstant

theorem constant_pos : 0 < constant :=
  mul_pos (by positivity) ballConstant_pos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → E} {R : ℝ} {y : X}

private theorem unit_estimate {c z : X} (hz : z ∈ Metric.ball c 1)
    (hs : ∀ v ∈ closedBall c 1, ContDiffAt ℝ ∞ f v) :
    ‖f z‖ ≤ ballConstant * (h2 (region c 1) f).toReal := by
  have hf : ContDiffOn ℝ ∞ f (region c 1) :=
    fun v hv => (hs v (ball_subset_closedBall hv)).contDiffWithinAt
  have hd : OrderedData (region c 1) 2 2 f (D₁ f) (D₂ f) :=
    ⟨mem_two (fun v hv => (hs v hv).continuousAt.continuousWithinAt),
      mem_two (fun v hv => (continuousAt_D₁ (hs v hv)).continuousWithinAt),
      mem_two (fun v hv => (continuousAt_D₂ (hs v hv)).continuousWithinAt),
      fun _ => ExteriorCutoff.first_weak hf, fun _ => ExteriorCutoff.second_weak hf⟩
  obtain ⟨u, hu, he, hb⟩ := Sobolev.Ball.continuous_representative zero_lt_one hd
  have heq : u z = f z := Measure.eqOn_open_of_ae_eq he isOpen_ball hu.continuousOn hf.continuousOn hz
  rw [← heq, h2_toReal_eq_Q hd]
  exact (hb z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

private theorem scale_bound {r w N : ℝ} (hr : 0 < r) (hw : 0 < w)
    (hl : w ≤ 4 * r) (hN : 0 ≤ N) :
    ballConstant * (4 / √r * (√2 * N)) ≤ constant * N / √w := by
  have hw' : √w ≤ 2 * √r := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hr.le]
    exact ⟨by positivity, by linarith⟩
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hw)).mpr
  have hC := ballConstant_pos
  refine (mul_le_mul_of_nonneg_left hw' (by positivity)).trans_eq ?_
  unfold constant
  field_simp
  ring

/-- At every exterior point, with the restricted multi-index norm. -/
theorem pointwise (hR : 1 ≤ R) (hf : ContDiffOn ℝ ∞ f (exterior R))
    (hm : MemWeighted (exterior R) 2 (-1/2) f) (hy : y ∈ exterior R) :
    ‖f y‖ ≤ constant * (weightedNorm (exterior R) 2 (-1/2) f).toReal / √(weight y) := by
  obtain ⟨r, c, z, hr, rfl, hz, hu, hw⟩ := unit_cover hR hy
  let v := fun x : X => f (r • x)
  have hs : ∀ x ∈ closedBall c 1, ContDiffAt ℝ ∞ v x := fun x hx =>
    (hf.contDiffAt ((exterior R).isOpen.mem_nhds (hu hx))).comp x
      (show ContDiffAt ℝ ∞ (fun z : X => r • z) x by fun_prop)
  have hd := rescale_h2 (U := region c 1) hr (hu.mono_left ball_subset_closedBall)
    (fun x hx => hw x (ball_subset_closedBall hx)) hf
  have he := hd.trans (mul_le_mul_right (ordered_weight_comparison hm.1 (-1/2)).2 _)
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.2.ne)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), show (2:ℕ).factorial = 2 from rfl, Nat.cast_ofNat] at hb
  exact (unit_estimate hz hs).trans ((mul_le_mul_of_nonneg_left hb ballConstant_pos.le).trans
    (scale_bound hr (weight_pos _) (hw z (ball_subset_closedBall hz)).2 ENNReal.toReal_nonneg))

end Curvature.Weighted.ExteriorMetric
