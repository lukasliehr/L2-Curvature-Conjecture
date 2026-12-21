import Curvature.Harmonic.Buffered
import Curvature.Harmonic.RadiusProperties
import Curvature.Geometry.BallVolume

/-!
# Ball inclusions in a rescaled harmonic chart

For `st:nonlinear:all-centers:small-balls`, the physical buffer
leaves room for a closed coordinate ball of radius twice the
requested radius. This permits the use of the centered ball
comparison in both directions, including at the largest subradius.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.SmallBalls

open LimitNotation

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] {g : BilinearField I M} {hg : IsRiemannian I g}
    {χ : OpenPartialHomeomorph M X} {p : M} {ε r R L : ℝ}

theorem centered (h : IsHarmonicChart hg p R ε χ) : p ∈ χ.source := by
  letI := hg.emetric
  rw [h.source]
  change EDist.edist p p < ENNReal.ofReal R
  rw [edist_self]
  exact ENNReal.ofReal_pos.mpr h.positive

theorem inclusions (hr : 0 < r)
    (h : IsHarmonicChart (rescaled_metric hg hr) p R ε χ)
    (hk : IsCompact (Harmonic.closedBall (rescaled_metric hg hr) p R))
    (hL : 0 < L) (hb : 2*L ≤ R/2) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) (L/2)) :
    hg.spatialBall p (a*r/2) ⊆ χ.source ∩ χ ⁻¹' ball 0 a ∧
    χ.source ∩ χ ⁻¹' ball 0 a ⊆ hg.spatialBall p (2*a*r) := by
  let H := rescaled_metric hg hr
  have ht := (closedBall_subset_closedBall hb).trans (Buffered.half_ball h hk)
  have hc (y) (hy : y ∈ ball (0:X) (2*L)) (v : X) :
      (1/2:ℝ)^2 * ‖v‖^2 ≤ Atlas.coefficients χ ((r^2)⁻¹ • g) y v v ∧
      Atlas.coefficients χ ((r^2)⁻¹ • g) y v v ≤ (2:ℝ)^2 * ‖v‖^2 := by
    obtain ⟨hl,hu⟩ := Buffered.comparison h hk y (ht (ball_subset_closedBall hy)) v
    exact ⟨(mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ)^2 ≤ 2⁻¹) (sq_nonneg _)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩
  have hsub {b : ℝ} (h₁ : 0 < b) (h₂ : b ≤ L) :=
    H.centered_ball_image h.atlas (centered h) h.centered (by positivity : 0 < 2*L)
      ht (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2) hc h₁ (by linarith)
  have hp := ha.1
  obtain ⟨hs, _, h₁⟩ := hsub (by positivity : 0 < a/2) (by linarith [ha.2])
  obtain ⟨hs', h₂, _⟩ := hsub (by positivity : 0 < 2*a) (by linarith [ha.2])
  rw [show a/2/(1/2) = a by ring] at h₁
  rw [show 2*a/2 = a by ring] at h₂
  rw [show a*r/2 = r*(a/2) by ring, show 2*a*r = r*(2*a) by ring,
    ← SpatialScaling.spatialBall_scale hg hr H, ← SpatialScaling.spatialBall_scale hg hr H]
  refine ⟨fun x hx => ⟨hs hx, h₁ (mem_image_of_mem χ hx)⟩, ?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := h₂ hx.2
  exact (χ.injOn (hs' hz) hx.1 he) ▸ hz

end Curvature.Harmonic.SmallBalls
