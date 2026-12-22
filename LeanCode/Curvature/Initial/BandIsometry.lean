import Curvature.Initial.BandIsometry.High
import Curvature.Initial.BandIsometry.Low

/-!
# Finite-band near-isometry

Proposition `st:scalar-assembly:band-isometry-prop`. A single constant
bounds all radial bands at the fixed ratio, as well as the entire
frequency ball at zero. The low ball is treated on the full spectral
L² space, using its automatic inclusion in the integral domain.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}
variable {D₁ A₁ L₁ C : ℝ}

def ballInput (B : ℝ) (hB : 2 ≤ B) (v : FIO.Scalar)
    (hv : ∀ᵐ ξ ∂volume, B < ‖ξ‖ → v ξ = 0) : D :=
  ⟨v,B,by linarith,hv⟩

namespace Comparison
variable (hc : Comparison Q ε R₀ u)
include hc

theorem band_isometry (h₁ : P1 a plus Symbol.one.bounded P B D₁)
    (h₂ : P2 a plus Symbol.one.bounded P B L A₁) (h₃ : P3 a plus Symbol.one.bounded P B L A₁)
    (h₄ : P4 a P B L₁) (h₈ : P8 a ε C)
    (hsmall : C*(B*P.cutoff L)^((5:ℝ)/2)*ε ≤ 1) (hΛ : 1 ≤ Λ) (hf : f ∈ band Λ B) :
    MemLp (a.M plus f) 2 volume ∧
      |lpNorm (a.M plus f) 2 volume ^ 2 - ‖f.val‖ ^ 2| ≤
        bandRho P L Q ε B D₁ A₁ L₁ C * ‖f.val‖ ^ 2 := by
  rcases le_or_gt (P.cutoff L) Λ with hcut|hcut
  · obtain ⟨hm,he⟩ := hc.high_isometry h₁ h₂ h₃ h₄ hΛ hcut hf
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  exact hc.low_isometry h₁.band_width h₈ hsmall (ball_of_low_band h₁.band_width hcut hf)

theorem ball_isometry (h₁ : P1 a plus Symbol.one.bounded P B D₁)
    (_h₂ : P2 a plus Symbol.one.bounded P B L A₁) (_h₃ : P3 a plus Symbol.one.bounded P B L A₁)
    (_h₄ : P4 a P B L₁) (h₈ : P8 a ε C)
    (hsmall : C*(B*P.cutoff L)^((5:ℝ)/2)*ε ≤ 1) (hf : BallSupport f B) :
    MemLp (a.M plus f) 2 volume ∧
      |lpNorm (a.M plus f) 2 volume ^ 2 - ‖f.val‖ ^ 2| ≤
        bandRho P L Q ε B D₁ A₁ L₁ C * ‖f.val‖ ^ 2 :=
  hc.low_isometry h₁.band_width h₈ hsmall (hf.mono_radius (P.outer_radius L h₁.band_width))

theorem ball_isometry_l2 (h₁ : P1 a plus Symbol.one.bounded P B D₁)
    (h₂ : P2 a plus Symbol.one.bounded P B L A₁) (h₃ : P3 a plus Symbol.one.bounded P B L A₁)
    (h₄ : P4 a P B L₁) (h₈ : P8 a ε C)
    (hsmall : C*(B*P.cutoff L)^((5:ℝ)/2)*ε ≤ 1)
    (v : FIO.Scalar) (hv : ∀ᵐ ξ ∂volume, B < ‖ξ‖ → v ξ = 0) :
    MemLp (a.M plus (ballInput B h₁.band_width v hv)) 2 volume ∧
      |lpNorm (a.M plus (ballInput B h₁.band_width v hv)) 2 volume ^ 2 - ‖v‖ ^ 2| ≤
        bandRho P L Q ε B D₁ A₁ L₁ C * ‖v‖ ^ 2 :=
  hc.ball_isometry h₁ h₂ h₃ h₄ h₈ hsmall (f := ballInput B h₁.band_width v hv) hv

end Comparison
end Curvature.Initial.ScalarAssembly
