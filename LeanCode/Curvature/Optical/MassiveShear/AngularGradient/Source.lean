import Curvature.Optical.MassiveShear.AngularGradient.Pointwise

/-!
# The entries of the two sources of the residual block

For `st:fd116-2:angular-gradient`. Every entry of the source of the residual and of the source of
its angular derivative is bounded by `Cη` at the order `-1/2`. Its `L²` norm on the section is at
most `Cη` plus a multiple of the norm of the comparison function.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open AngularGradient (Entry fourCost fourCost_pos)
open Angular (Sphere Space planeAt)
open CutTrace (multiplierCost multiplierCost_nonneg)
open Heat.Parameter (Time)
open PhaseSlab (chiHat tau)
open Sharp (X)
open Sharp.Frame (Word)
open Transverse (Sized)

private theorem tail_algebra {x₁ x₂ x₃ x₄ τ d c f K q z n p r : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (h₁ : x₁ = (τ + d) * f) (hτ : |τ| ≤ 3/2*c) (hc : c ≤ q) (hd : |d| ≤ q) (hf : |f| ≤ 2*K*q)
    (h₂ : |x₂| ≤ 2*K*n) (h₃ : |x₃| ≤ 5*(p + r)) (hr : r ≤ q*q*K) (h₄ : |x₄| ≤ 5*K*(q*(q+z))) :
    |-(1/2)*x₁ - x₂ + x₃ - x₄| ≤ 5*p + (13*K*(q*q) + 5*K*(q*z) + 2*K*n) := by
  have e₁ : |τ + d| ≤ 5/2*q := (abs_add_le _ _).trans (by linarith)
  have e₂ : |x₁| ≤ 5*K*(q*q) := by
    rw [h₁,abs_mul]
    refine (mul_le_mul e₁ hf (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have e₃ : |(1/2)*x₁| ≤ 5/2*K*(q*q) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  have e₄ : 0 ≤ K*(q*q) := by positivity
  have e₅ : -(1/2)*x₁ - x₂ + x₃ - x₄ = x₃ - ((1/2)*x₁ + x₂ + x₄) := by ring
  rw [e₅]
  refine (abs_sub _ _).trans ((add_le_add h₃ ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add e₃ h₂)) h₄))).trans ?_)
  nlinarith

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}

section Tail

variable (D : Prepared K T prof S h η) (U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ)
    (v : ℝ) (θ : Sphere) (t : Time S) (ϑ : planeAt θ) (i : Fin 2) (y : X)

/-- The part of the second source without `Ξ` and the incoming derivative of the shear. -/
def secondTail : ℝ :=
  D.residualSecond U t ((D.sheet v θ t).Φ y) θ (direction θ ϑ) ((D.sheet v θ t).E y i) +
    D.curvatureXi ((D.sheet v θ t).Φ y) θ (direction θ ϑ) ((D.sheet v θ t).E y i) +
      1/2 * (untwo (D.phase.DP θ (fun q => two (chiHat D.phase q θ)) ((D.sheet v θ t).Φ y)
        (D.phase.B ((D.sheet v θ t).Φ y) θ))).flip
          (D.phase.W ((D.sheet v θ t).Φ y) θ (direction θ ϑ)) ((D.sheet v θ t).E y i)

theorem secondTail_eq : D.secondTail U v θ t ϑ i y =
    -(1/2) * ((tau D.phase ((D.sheet v θ t).Φ y) θ + (D.phase.jet ((D.sheet v θ t).Φ y) θ).d) *
      (untwo (two (chiHat D.phase ((D.sheet v θ t).Φ y) θ))).flip
        (D.phase.W ((D.sheet v θ t).Φ y) θ (direction θ ϑ)) ((D.sheet v θ t).E y i)) -
      (untwo (D.phase.DP θ (fun q => D.at U t q θ) ((D.sheet v θ t).Φ y)
        (D.phase.N ((D.sheet v θ t).Φ y) θ))).flip
          (D.phase.W ((D.sheet v θ t).Φ y) θ (direction θ ϑ)) ((D.sheet v θ t).E y i) +
      D.phase.dang₁ ((D.sheet v θ t).Φ y) (D.quadratic ((D.sheet v θ t).Φ y)) θ (direction θ ϑ)
        ((D.sheet v θ t).E y i) -
      D.residualTwist U ((D.sheet v θ t).Φ y) θ (direction θ ϑ) ((D.sheet v θ t).E y i) := by
  rw [secondTail,residualSecond,untwo_two]
  simp only [sub_apply,add_apply,neg_apply,smul_apply,smul_eq_mul]
  ring

end Tail

variable {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
    (t : Time S) {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1)

include H in
theorem Split.residual_size (y : X) : D.phase.size ((D.sheet v θ t).Φ y) θ
    (D.residual U ((D.sheet v θ t).Φ y) θ) ≤ D.opticalSize θ ((D.sheet v θ t).Φ y) +
      ‖D.components v θ U Z (t.val,y)‖ := by
  have h₁ := (H.component_sizes v θ t y).1
  have h₂ : D.at U t ((D.sheet v θ t).Φ y) θ = U ((D.sheet v θ t).Φ y) θ :=
    (H.at_value t ((D.sheet v θ t).κ y) θ).1
  rw [h₂] at h₁
  exact (D.phase.size_sub _ _).trans (add_le_add ((D.chiHat_size θ
    (D.sheet v θ t).time).trans (D.optical_sizes θ ((D.sheet v θ t).Φ y)).1.2.1) h₁)

include H hϑ in
/-- The tail of the second source is at most `5|D_ωχ||κ| + 13Kq² + 5Kqz + 2Kn`. -/
theorem Split.tail_le (i : Fin 2) (y : X) : |D.secondTail U v θ t ϑ i y| ≤
    5 * (D.mag θ (fun p => two (D.phase.dchi p θ (direction θ ϑ))) ((D.sheet v θ t).Φ y) *
      D.mag θ (fun p => AngularGeometry.one (D.phase.jet p θ).kappa) ((D.sheet v θ t).Φ y)) +
      (13*K * (D.opticalSize θ ((D.sheet v θ t).Φ y) * D.opticalSize θ ((D.sheet v θ t).Φ y)) +
        5*K * (D.opticalSize θ ((D.sheet v θ t).Φ y) * ‖D.components v θ U Z (t.val,y)‖) +
          2*K * ‖normalU D U Z v θ t y‖) := by
  have hp : ((D.sheet v θ t).Φ y).1 ∈ Icc 0 S := (D.sheet v θ t).time
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hK := D.K_pos.le
  have hq := D.opticalSize_nonneg θ ((D.sheet v θ t).Φ y)
  obtain ⟨⟨s₁,s₂,s₃⟩,-,s₅⟩ := D.optical_sizes θ ((D.sheet v θ t).Φ y)
  have a₀ := D.speed_root v θ t hϑ y
  have a₁ := trace_le hp hθ (P := D.phase) (D.phase.laws hp hθ).chi_proj_left
  have a₂ := (D.flip_le v θ t hϑ (two (chiHat D.phase ((D.sheet v θ t).Φ y) θ)) i y).trans
    (mul_le_mul_of_nonneg_left ((D.chiHat_size θ hp).trans s₂) (by positivity))
  have a₃ := (D.flip_le v θ t hϑ (D.phase.DP θ (fun q => D.at U t q θ) ((D.sheet v θ t).Φ y)
    (D.phase.N ((D.sheet v θ t).Φ y) θ)) i y).trans
      (mul_le_mul_of_nonneg_left (H.normal_sizes v θ t y).1 (by positivity))
  have a₄ := ((D.sheet v θ t).component_one y _ i).trans
    (H.angularEquations.quadratic_bound hp θ (direction θ ϑ))
  have a₅ := ((D.sheet v θ t).component_one y _ i).trans
    (H.angularEquations.twist_bound hp θ (direction θ ϑ))
  have r₁ := H.residual_size v θ t y
  have n₁ := D.phase.size_nonneg (p := (D.sheet v θ t).Φ y) (θ := θ)
    (two (D.phase.jet ((D.sheet v θ t).Φ y) θ).theta)
  have n₂ := D.phase.size_nonneg (p := (D.sheet v θ t).Φ y) (θ := θ)
    (D.residual U ((D.sheet v θ t).Φ y) θ)
  have n₃ := D.phase.size_nonneg (p := (D.sheet v θ t).Φ y) (θ := θ)
    (two (D.phase.jet ((D.sheet v θ t).Φ y) θ).eta)
  rw [secondTail_eq]
  refine tail_algebra hK hq rfl a₁ s₂ s₅ a₂ a₃ a₄ ?_ (a₅.trans ?_)
  · exact mul_le_mul (mul_le_mul s₂ s₃ n₃ hq) a₀ (Real.sqrt_nonneg _) (mul_nonneg hq hq)
  · rw [mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a₀ (by norm_num)) (mul_le_mul s₁ r₁ n₂ hq)
      (mul_nonneg n₁ n₂) (by positivity)

end Prepared

end Curvature.Optical.MassiveShear
