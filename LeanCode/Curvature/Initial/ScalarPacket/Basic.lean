import Curvature.Initial.FarPacket.Basic
import Curvature.Initial.WordDerivatives
import Curvature.Initial.GlobalGram
import Curvature.Initial.ShellIntegration

/-!
# Profiles and band estimates for scalar assembly

Fix each profile before the geometric input. The angular defect
uses the signed phase conventions. Its product with a word has
index one, while either flux or leading factor preserves the index.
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

def one : Word := ⟨0,fun _ => 1,Profile.one⟩
def speed : Word := ⟨0,State.c,Profile.inverse⟩
def lapse : Word := ⟨1,fun z => State.c z - 1,Profile.c_error⟩
def defect (j : Fin 3) : Word := ⟨1,State.r j,Profile.r_error j⟩

def product (W : Word) (j : Fin 3) : Word :=
  ⟨1,W.value * State.r j,by
    have hh := W.profile.mul (Profile.r_error j)
    rwa [max_eq_right (show W.index ≤ 1 by omega)] at hh⟩

def flux (W : Word) (j : Fin 3) : Word :=
  ⟨W.index,W.value * (State.lapse * State.N j),by
    simpa only [max_self,max_eq_left (show 0 ≤ W.index by omega)] using
      W.profile.mul (Profile.lapse.mul (Profile.normal j))⟩

def leading (W : Word) (j : Fin 3) : Word :=
  ⟨W.index,W.value * State.q j,by
    simpa only [max_eq_left (show 0 ≤ W.index by omega)] using W.profile.mul (Profile.derivative j)⟩

variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

@[simp] theorem one_size (ε : ℝ) : one.V ε = 1 := pow_zero _
@[simp] theorem speed_size (ε : ℝ) : speed.V ε = 1 := pow_zero _
@[simp] theorem lapse_size (ε : ℝ) : lapse.V ε = ε := pow_one _
@[simp] theorem defect_size (j : Fin 3) (ε : ℝ) : (defect j).V ε = ε := pow_one _
@[simp] theorem product_size (W : Word) (j : Fin 3) (ε : ℝ) : (product W j).V ε = ε := pow_one _
@[simp] theorem flux_size (W : Word) (j : Fin 3) (ε : ℝ) : (flux W j).V ε = W.V ε := rfl
@[simp] theorem leading_size (W : Word) (j : Fin 3) (ε : ℝ) : (leading W j).V ε = W.V ε := rfl

theorem one_eq (D : Input P ε) : amplitude D one = Symbol.one.value :=
  funext fun _ => Complex.ofReal_one

theorem defect_eq (D : Input P ε) (j : Fin 3) (z : Space × Sphere) :
    amplitude D (defect j) z = (Bounds.r D.u plus z j : ℂ) :=
  congrArg Complex.ofReal (D.prepared.r_expansion plus z.2 z.1 j).2

theorem leading_eq (D : Input P ε) (W : Word) (j : Fin 3) :
    amplitude D (leading W j) = Differentiate.leading (Inversion.p D.u plus) (amplitude D W) j := by
  funext z
  rw [WordDerivatives.leading_eq]
  change ((W.amplitude D plus z * State.q j (D.prepared.state plus z) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul,D.prepared.q_profile]
  rfl

theorem flux_eq (D : Input P ε) (W : Word) (j : Fin 3) :
    amplitude D (flux W j) = ShellIntegration.flux D.phase plus (amplitude D W) j := by
  funext z
  change ((W.amplitude D plus z * (D.prepared.a plus z.2 z.1 *
    D.prepared.N plus z.2 z.1 j) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul]
  rfl

structure Band (D : Input P ε) (W : Word) (B : ℝ) : Prop where
  band : ∀ hb : Bounded (amplitude D W), ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {f : Bounds.D}, f ∈ band Λ 2 →
    extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (B * W.V ε) * ‖f.val‖ₑ
  ball : ∀ hb : Bounded (amplitude D W), ∀ {f : Bounds.D}, BallSupport f 2 →
    extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (B * W.V ε) * ‖f.val‖ₑ

def High (P : Parameters) (K B R : ℝ) :=
  ∀ {ε : ℝ} (D : Input P ε) (W : Word), Sizes D W K → (∀ j, Sizes D (flux W j) K) →
    Band D one B → Band D W B → (∀ j, Band D (flux W j) B) → (∀ j, Band D (leading W j) B) →
    ∀ hb : Bounded (amplitude D W), P6 D.phase plus hb (R * (W.V ε)^2)

end Curvature.Initial.ScalarPacket
