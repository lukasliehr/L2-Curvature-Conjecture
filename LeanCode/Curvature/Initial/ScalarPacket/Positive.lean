import Curvature.Initial.ScalarPacket.Prepared
import Curvature.Initial.ScalarPacket.Annular
import Curvature.Initial.PacketHigh

/-!
# Plus-branch conclusion on the common partition

Supply the high-shell estimates without changing the previously
selected band parameters. The integral of each bounded-frequency
input has the same Cartesian and polar representative, before the
ambient L² extension is taken.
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

theorem positive (P : Parameters) (N : Partitions) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ ∈ Ioc (0:ℝ) P.ε₀, ∀ {ε : ℝ} (D : Input P ε), ε ≤ δ → Plus D K :=
  prepared P N (fun hK hB => PacketHigh.high P N hK hB)

theorem representatives (D : Input P ε) (σ : Inversion.Sign)
    {b : Inversion.Amplitude} (hb : Bounded b) (f : Bounds.D) :
    D.phase.T σ hb f = ScalarAssembly.polar (Inversion.p D.u σ) b f.val ∧
    D.phase.T σ hb f = Differentiate.T (Inversion.p D.u σ) b f.val ∧
    ∀ x, Integrable (Bounds.kernel (Inversion.p D.u σ) b f.val x) volume :=
  ⟨D.phase.polar_value σ hb f (Lp.stronglyMeasurable f.val).measurable .rfl,
    WordDerivatives.T_eq D.phase σ hb f,
    Bounds.section_integrable (D.phase.signed σ).smooth.continuous.measurable hb f⟩

theorem scalar_comparison (h : PacketReflection.Result D K) (σ : Inversion.Sign) (f : Bounds.D) :
    |lpNorm (D.phase.M σ f) 2 volume ^ 2 - ‖f.val‖^2| ≤ 1/4 * ‖f.val‖^2 := by
  obtain ⟨T,ht,hh⟩ := h.one σ
  have he : D.phase.M σ f =ᵐ[volume] T f.val := (ht.agrees f).symm
  rw [← toReal_eLpNorm ((Lp.memLp _).ae_eq he.symm).1,eLpNorm_congr_ae he,← Lp.norm_def]
  exact hh f.val

end Curvature.Initial.ScalarPacket
