import Curvature.Initial.ShellIntegration.Terms

/-!
# The pairing estimate on compact tests

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). One
constant covers all widths, all one-sided shells and every
choice of fine partition with the given support constant.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Sobolev (classicalGradient)

def constant (A C : ℝ) := max (3*A) (max (frozenCost A C) (angularCost A C))

theorem constant_one {A : ℝ} (ha : 1 ≤ A) (C : ℝ) : 1 ≤ constant A C :=
  le_trans (by linarith : 1 ≤ 3*A) (le_max_left ..)

def bracket (Λ h m d : ℝ) := Λ⁻¹ * d + (Λ*h^2)^(-(1/4:ℝ)) * m + h * √m * √d

private theorem combine {A C Λ h m d V F : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (hv : 0 ≤ V) (hf : 0 ≤ F) :
    3*A*V*F * (Λ⁻¹ * d) +
      (angularCost A C * V * F * (h * √m * √d) +
        frozenCost A C * V * F * (Λ*h^2)^(-(1/4:ℝ)) * m) ≤
      constant A C * V * F * bracket Λ h m d := by
  have ha : 3*A ≤ constant A C := le_max_left ..
  have hb : angularCost A C ≤ constant A C := (le_max_right ..).trans (le_max_right ..)
  have hc : frozenCost A C ≤ constant A C := (le_max_left ..).trans (le_max_right ..)
  have he (K v : ℝ) (hk : K ≤ constant A C) (hp : 0 ≤ v) :
      K * V * F * v ≤ constant A C * V * F * v := by gcongr
  rw [mul_assoc (frozenCost A C * V * F)]
  refine (add_le_add (he _ _ ha (by positivity))
    (add_le_add (he _ _ hb (by positivity)) (he _ _ hc (by positivity)))).trans_eq ?_
  unfold bracket
  ring

namespace Data
variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

include H

theorem compact (hC : 0 ≤ C) (Q : Fine C h) {f : D} (hf : Shell Λ f)
    {v : Space → ℂ} (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v) :
    ‖pair (a.T σ H.bounded f) v‖ ≤ constant A C * V * ‖f.val‖ *
      bracket Λ h.val (lpNorm v 2 volume) (lpNorm (classicalGradient v) 2 volume) := by
  obtain ⟨z,hz,rfl,hy⟩ := hf.divide H.scale
  have hd := Sobolev.classicalGradient_memLp hv hk 2
  rw [H.identity hv hk hz]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,one_mul]
  exact (add_le_add (H.components_bound hz hv hd hy) (H.divided_bound hz hC Q hv hk hy)).trans
    (combine H.Λ_pos h.property.1 lpNorm_nonneg lpNorm_nonneg H.pos.le (norm_nonneg _))

end Data
end Curvature.Initial.ShellIntegration
