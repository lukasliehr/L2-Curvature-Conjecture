import Curvature.Initial.ScalarPacket.Positive
import Curvature.Initial.PacketReflection

/-!
# The scalar operator and the Cauchy amplitudes

Theorem `st:scalar-assembly:selected-packet:conclusion`. The two
signed branches share the constants and the size threshold. Their
bounded extensions agree with the integral on the full ball-supported
subspace. Derivatives use the weak Cartesian gradient on the domain
of multiplication by the radius.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarPacket
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (Profile State Bounded)
open ScalarAssembly (Partitions band BallSupport extended P1 P2 P3 P5 P6 Symbol)
open GlobalGram (Operator Agrees)
open SmoothProfile (Sizes)
open Optical.NormalData (plus minus)
open WordDerivatives (amplitude)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

theorem conclusion (P : Parameters) (N : Partitions) : Conclusion P := by
  obtain ⟨K,hK,δ,hδ,hh⟩ := positive P N
  exact ⟨K,hK,δ,hδ,fun D he => PacketReflection.result (hh D he)⟩

theorem uniform (P : Parameters) (N : Partitions) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ ∈ Ioc (0:ℝ) P.ε₀,
      ∀ {ε : ℝ} (D : Input P ε), ε ≤ δ → PacketReflection.Result D K :=
  conclusion P N

theorem band_derivative {P : Parameters} {ε A Λ B : ℝ} {D : Input P ε}
    {σ : Inversion.Sign} {b : Inversion.Amplitude} {hb : Bounded b} {U : Operator}
    (h : PacketReflection.Extension D σ hb A U)
    (hB : 0 < B) (hΛ : 0 < Λ) {f : Bounds.D} (hf : f ∈ band Λ B) :
    WordDerivatives.Bound (U f.val) (A * (B*Λ) * ‖f.val‖) := by
  apply h.ball f (B*Λ) (by positivity)
  change ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc (Λ/B) (B*Λ) → f.val ξ = 0 at hf
  exact hf.mono fun _ hx hξ => hx fun h => hξ.not_ge h.2

end Curvature.Initial.ScalarPacket
