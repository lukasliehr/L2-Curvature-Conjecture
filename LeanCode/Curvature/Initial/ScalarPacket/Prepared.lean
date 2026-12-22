import Curvature.Initial.ScalarPacket.Plus
import Curvature.Initial.FarPacket
import Curvature.Initial.PacketIsometry
import Curvature.Initial.PacketReflection.Basic

/-!
# Common parameters for the scalar packet

Use the far estimates and the isometry comparison at the same
partition and separation. The dyadic high-pair estimate and the
reflection step are separated from the finite-list assembly.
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

variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

def Conclusion (P : Parameters) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ δ ∈ Ioc (0:ℝ) P.ε₀,
    ∀ {ε : ℝ} (D : Input P ε), ε ≤ δ → PacketReflection.Result D K

theorem prepared (P : Parameters) (N : Partitions) (hH : HighSupply P) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ ∈ Ioc (0:ℝ) P.ε₀, ∀ {ε : ℝ} (D : Input P ε), ε ≤ δ → Plus D K :=
  plus_branch (N := N) (fun W => FarPacket.far P W N le_rfl) hH
    (fun hK hA hR hL => PacketIsometry.comparison P N hK hA hR hL)

theorem signed (P : Parameters) (N : Partitions) (hH : HighSupply P)
    (hs : ∀ {ε K : ℝ} {D : Input P ε}, Plus D K → PacketReflection.Result D K) :
    Conclusion P := by
  obtain ⟨K,hK,δ,hd,h⟩ := prepared P N hH
  exact ⟨K,hK,δ,hd,fun D he => hs (h D he)⟩

end Curvature.Initial.ScalarPacket
