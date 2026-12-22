import Curvature.Initial.PacketInput.Basic
import Curvature.FIO.Branch.Basic

/-!
# Threshold chosen before the selected phase

Lemma `st:fd028-2:chart`. The bound on the weighted cutoff
derivative uses only the fixed cutoff. Its value enters the
smallness threshold together with the geometric constants.
-/

open Filter Set Manifold Metric
open scoped ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.SelectedChart
open Angular (Sphere planeAt)
open Initial.PacketInput (Parameters)
open Initial.Bounds (Φ)
open Initial.Differentiate (unit unit_apply)
open Initial.Inversion (p)
open Optical.NormalData (plus minus)
open Branch (Sign homogeneous deviation mixed)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


structure Cutoff where
  ρ : X → ℝ
  smooth : ContDiff ℝ ∞ ρ
  radial : ∀ ξ ζ, ‖ξ‖ = ‖ζ‖ → ρ ξ = ρ ζ
  range : ∀ ξ, ρ ξ ∈ Icc (0:ℝ) 1
  low : ∀ ξ, ‖ξ‖ ≤ 1 → ρ ξ = 0
  high : ∀ ξ, 2 ≤ ‖ξ‖ → ρ ξ = 1

namespace Cutoff
variable (χ : Cutoff)

theorem bounded : BddAbove (Set.range fun ξ => ‖ξ‖ * ‖fderiv ℝ χ.ρ ξ‖) := by
  have hc := (continuous_norm.mul (χ.smooth.continuous_fderiv (by simp)).norm)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,?_⟩
  rintro _ ⟨ξ,rfl⟩
  change ‖ξ‖ * ‖fderiv ℝ χ.ρ ξ‖ ≤ max C 0
  by_cases h : 2 < ‖ξ‖
  · have hh : χ.ρ =ᶠ[𝓝 ξ] fun _ => 1 :=
      ((isOpen_lt continuous_const continuous_norm).eventually_mem h).mono
        fun _ hy => χ.high _ (le_of_lt hy)
    rw [hh.fderiv_eq (𝕜 := ℝ),fderiv_const_apply,norm_zero,mul_zero]
    exact le_max_right ..
  exact (le_abs_self _).trans ((hC ξ (mem_closedBall_zero_iff.mpr (le_of_not_gt h))).trans
    (le_max_left ..))

theorem nonneg : 0 ≤ Branch.cutoffNorm χ.ρ :=
  (show 0 ≤ ‖(0:X)‖ * ‖fderiv ℝ χ.ρ 0‖ by positivity).trans
    (le_csSup χ.bounded (mem_range_self 0))

end Cutoff

def threshold (P : Parameters) (χ : Cutoff) :=
  min P.ε₀ ((2:ℝ)^(-(12:ℤ)) / ((1 + Branch.cutoffNorm χ.ρ) * P.C))

theorem threshold_mem (P : Parameters) (χ : Cutoff) :
    threshold P χ ∈ Ioc (0:ℝ) P.ε₀ := by
  have hp := P.pos
  have hn := χ.nonneg
  exact ⟨lt_min P.range.1 (by positivity),min_le_left _ _⟩

theorem weighted {P : Parameters} {ε : ℝ} (χ : Cutoff) (h : ε ≤ threshold P χ) :
    (1 + Branch.cutoffNorm χ.ρ) * (P.C * ε) ≤ (2:ℝ)^(-(12:ℤ)) := by
  have hp := P.pos
  have hn := χ.nonneg
  rw [← mul_assoc,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (le_min_iff.mp h).2

end Curvature.FIO.SelectedChart
