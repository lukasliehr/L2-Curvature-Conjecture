import Curvature.Exterior.GreenLapse.Abstract
import Curvature.Exterior.GreenLapse.Average
import Curvature.Exterior.GreenLapse.Cutoffs
import Curvature.Exterior.GreenLapse.Identify

/-!
# Local control of a nonnegative Poisson source

Lemma 70.15 (`st:fd094-1:green-lapse`). The constant depends only
on the ellipticity bound. The far source is charged by its integral.
The upper bound on the source itself is required only on the ball.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure laplacian)
open Initial.Continuity (dV)
open Parabolic.Graph (Field gradientLength)
open Green (Source UnitSource inverse)

def constant (Λ : ℝ) := cost (sobolevCost Λ) (volumeCost Λ) (cutoffCost Λ)

variable {Λ r B : ℝ} {g : Field} {w F : X → ℝ}

theorem constant_pos (hΛ : 1 ≤ Λ) : 0 < constant Λ :=
  cost_pos (sobolevCost_pos hΛ).le (volumeCost_pos hΛ).le (cutoffCost_pos hΛ).le

theorem Metric.estimate (h : Metric Λ g) (hw : ContDiff ℝ ∞ w)
    (h6 : MemLp w 6 (volumeMeasure h.riemannian))
    (h2 : MemLp (h.riemannian.differentialNorm w) 2 (volumeMeasure h.riemannian))
    (he : ∀ y, F y = -laplacian h.riemannian w y) (hn : ∀ y, 0 ≤ F y)
    (hi : Integrable F (volumeMeasure h.riemannian))
    (hf : MemLp F (6/5) (volumeMeasure h.riemannian))
    (x : X) (hr : 0 < r) (hB : 0 ≤ B) (hb : ∀ y ∈ Metric.ball x r, F y ≤ B) :
    0 ≤ w x ∧ w x ≤ constant Λ * (r^2 * B + (∫ y, F y ∂volumeMeasure h.riemannian) / r) := by
  let μ := volumeMeasure h.riemannian
  let f : Source h.riemannian := hf.toLp F
  have ha : ⇑f =ᵐ[μ] F := hf.coeFn_toLp
  have hs := h.sobolev
  have hv := h.identify hs hw h6 h2 f (ha.trans (Eventually.of_forall he))
  have hp : ∀ᵐ y ∂μ, 0 ≤ f y := ha.mono fun y hy => (hn y).trans_eq hy.symm
  have hl : ∀ᵐ y ∂μ, y ∈ Metric.ball x r → f y ≤ B :=
    ha.mono fun y hy hmem => hy.trans_le (hb y hmem)
  obtain ⟨χ,θ,hc,hχ,hθ⟩ := h.cutoffs x hr
  have hg : ∀ᶠ y in 𝓝 x, χ.val y = 1 ∧ θ.val y = 0 :=
    Filter.mem_of_superset (Metric.ball_mem_nhds x (by positivity : 0 < r/4)) (fun _ hy => ⟨hχ hy,hθ hy⟩)
  refine of_averages hw.continuous h6 hg fun q hq h₁ h₂ => ?_
  have eq : (∫ y, q y * w y ∂volumeMeasure h.riemannian) =
      ∫ y, q y * (inverse hs f).value y ∂volumeMeasure h.riemannian := by
    exact integral_congr_ae (hv.mono fun y hy => congrArg (q y * ·) hy.symm)
  rw [eq]
  refine ⟨integral_nonneg_of_ae ?_,?_⟩
  · filter_upwards [hq.nonnegative,Green.inverse_nonneg hs hp] with y hy hy'
    exact mul_nonneg hy hy'
  · have H := average hs (volumeCost_pos h.one).le (cutoffCost_pos h.one).le
      hr hB measurableSet_ball (h.volume_ball x hr) hc (hi.congr ha.symm) hp hl hq h₁ h₂
    rw [integral_congr_ae ha] at H
    exact H

/-- Cartesian form of the same estimate, using the exact metric
volume and spatial gradient length of the exterior input. -/
theorem green_lapse (h : Metric Λ g) (hw : ContDiff ℝ ∞ w)
    (h6 : MemLp w 6 (dV g)) (h2 : MemLp (gradientLength g w) 2 (dV g))
    (he : ∀ y, F y = -laplacian h.riemannian w y) (hn : ∀ y, 0 ≤ F y)
    (hi : Integrable F (dV g)) (hf : MemLp F (6/5) (dV g))
    (x : X) (hr : 0 < r) (hB : 0 ≤ B) (hb : ∀ y ∈ Metric.ball x r, F y ≤ B) :
    0 ≤ w x ∧ w x ≤ constant Λ * (r^2 * B + (∫ y, F y ∂dV g) / r) := by
  rw [← h.volume_eq] at h6 h2 hi hf ⊢
  rw [← h.length_eq] at h2
  exact h.estimate hw h6 h2 he hn hi hf x hr hB hb

end Curvature.Exterior.GreenLapse
