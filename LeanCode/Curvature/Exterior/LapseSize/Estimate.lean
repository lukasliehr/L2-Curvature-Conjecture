import Curvature.Exterior.GreenLapse
import Curvature.Exterior.LapseSize.Annulus
import Curvature.Exterior.LapseSize.Source

/-!
# The lapse bound on the smaller annulus

For `st:fd094-1:lapse-size` the pointwise assumption on k is
used for the global source membership and the ball bound. The
constant depends only on the ellipticity, K and the coefficient
of the exterior decay estimate. No compact-core bound enters it.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.LapseSize
open Harmonic (X laplacian)
open Initial.Continuity (tensorLength)

def constant (Λ K L₀ : ℝ) :=
  GreenLapse.constant Λ * ((1/64)^2*L₀^2 + 64*K^2)

def Decay (f : Fields) (η L₀ : ℝ) (j₀ : ℕ) :=
  ∀ j ≥ j₀, ∀ t ∈ Icc 0 f.S, ∀ x ∈ buffer (radius j) 0,
    tensorLength (f.spatial t) (f.k t) x ≤ L₀ * η * radius j ^ (-(3/2:ℝ))

variable {p : Parameters} {η t L₀ : ℝ} {f : Fields} {j₀ j : ℕ}
    (d : Input p η f) (h : Decay f η L₀ j₀) (ht : t ∈ Icc 0 f.S)
include d h ht

theorem source_local (hj : j₀ ≤ j) {x : X} (hx : x ∈ buffer (radius j) 0) :
    f.lapseSource t x ≤ L₀^2 * η^2 / radius j ^ 3 := by
  refine (d.lapseSource_le ht x).trans
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (h j hj t ht x hx) 2).trans_eq ?_)
  rw [mul_pow,mul_pow,Real.rpow_neg (radius_pos j).le,inv_pow,
    ← Real.rpow_mul_natCast (radius_pos j).le]
  norm_num
  ring

theorem estimate (he : ∀ y, f.lapseSource t y =
    -laplacian (d.leaf_metric ht).riemannian (fun x => 1 - f.lapse t x) y)
    (hj : j₀ ≤ j) {x : X} (hx : x ∈ buffer (radius j) 1) :
    0 ≤ 1 - f.lapse t x ∧ 1 - f.lapse t x ≤ constant p.Λ p.K L₀ * (η^2 / radius j) := by
  have hr := radius_pos j
  have hm := d.lapseSource_integrable ht
  have hn := d.lapseSource_nonneg ht
  have hf := source_mem (d.lapseSource_continuous ht) hn hm
    (j₀ := j₀) (L₀ := L₀) (η := η) (fun _ hk _ hy => source_local d h ht hk hy)
  have hc := GreenLapse.constant_pos p.ellipticity
  obtain ⟨hl,hu⟩ := GreenLapse.green_lapse (d.leaf_metric ht)
    (contDiff_const.sub (d.leaf_lapse ht)) (d.six t ht) (d.lapseDefect_grad ht)
    he hn hm hf x (by positivity : 0 < radius j / 64)
    (by positivity : 0 ≤ L₀^2 * η^2 / radius j ^ 3)
    (fun _ hy => source_local d h ht hj (ball_subset hx hy))
  exact ⟨hl,hu.trans (numerical hc.le hr (d.lapseSource_integral_le ht))⟩

end Curvature.Exterior.LapseSize
