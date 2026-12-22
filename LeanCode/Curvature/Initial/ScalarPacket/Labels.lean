import Curvature.Initial.ScalarPacket.Basic

/-!
# The two finite lists of amplitude labels

The first five labels are the constant and the four linear
defects. The three mixed products and six unordered quadratic
products enlarge that list to fourteen. Keep labels distinct
even when the evaluated amplitudes coincide.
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

inductive Primary
  | scalar
  | temporal
  | spatial (i : Fin 3)
  deriving Fintype

inductive Label
  | main (i : Primary)
  | mixed (j : Fin 3)
  | pair (ij : {ij : Fin 3 × Fin 3 // ij.1 ≤ ij.2})
  deriving Fintype

inductive Test
  | base (i : Label)
  | transport (i : Label) (j : Fin 3)
  | rate (i : Label) (j : Fin 3)
  deriving Fintype

def Primary.word : Primary → Word
  | scalar => one
  | temporal => lapse
  | spatial j => defect j

def Label.word : Label → Word
  | main i => i.word
  | mixed j => product lapse j
  | pair ij => product (defect ij.val.1) ij.val.2

def Test.word : Test → Word
  | base i => i.word
  | transport i j => flux i.word j
  | rate i j => leading i.word j

theorem label_count : Fintype.card Label = 14 := by
  decide

variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

theorem product_amplitude (D : Input P ε) (W : Word) (j : Fin 3) (z : Space × Sphere) :
    amplitude D (product W j) z = amplitude D W z * amplitude D (defect j) z := by
  change ((W.amplitude D plus z * (defect j).amplitude D plus z : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul]
  rfl

theorem Primary.product_label (i : Primary) (j : Fin 3) :
    ∃ l : Label, (l.word.index = 1) ∧ ∀ {P : Parameters} {ε : ℝ} (D : Input P ε),
      amplitude D l.word = amplitude D (product i.word j) := by
  cases i with
  | scalar =>
    refine ⟨.main (.spatial j),rfl,fun D => ?_⟩
    funext z
    rw [product_amplitude]
    change amplitude D (defect j) z = amplitude D one z * amplitude D (defect j) z
    rw [one_eq]
    exact (one_mul _).symm
  | temporal => exact ⟨.mixed j,rfl,fun _ => rfl⟩
  | spatial k =>
    rcases le_total k j with h|h
    · exact ⟨.pair ⟨(k,j),h⟩,rfl,fun _ => rfl⟩
    refine ⟨.pair ⟨(j,k),h⟩,rfl,fun D => ?_⟩
    change amplitude D (product (defect j) k) = amplitude D (product (defect k) j)
    funext z
    rw [product_amplitude,product_amplitude,mul_comm]

def Isometry (P : Parameters) (N : Partitions) (L : ℕ) (K A R δ : ℝ) :=
  ∀ {ε : ℝ} (D : Input P ε), ε ≤ δ →
    P2 D.phase plus Symbol.one.bounded N 2 L (A*ε) →
    P3 D.phase plus Symbol.one.bounded N 2 L (A*ε) →
    P6 D.phase plus Symbol.one.bounded R →
    (∀ f, extended (D.phase.M plus f) ≤ ENNReal.ofReal K * ‖f.val‖ₑ) →
    (∀ j, ∀ hb : Bounded (amplitude D (defect j)), ∀ f,
      extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (K*ε) * ‖f.val‖ₑ) →
    ∀ U, Agrees D.phase plus Symbol.one.bounded U →
      ∀ f, |‖U f‖^2 - ‖f‖^2| ≤ 1/4 * ‖f‖^2

end Curvature.Initial.ScalarPacket
