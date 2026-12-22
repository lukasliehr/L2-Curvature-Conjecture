import Curvature.Initial.PacketReflection.Conjugation
import Curvature.Initial.SmoothProfile.Control

/-!
# Reflection of the six packet profiles

The speed and its error are even under simultaneous reflection of
the phase sign and the direction. Each Cartesian defect is odd.
The six profiles are bounded on the same compact state space for
either sign, independently of any operator estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology ComplexConjugate Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketReflection
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (D Bounded)
open ScalarAssembly (Symbol)
open Optical.NormalData (plus minus)
open Inversion (Sign Amplitude)
open FIO.Coercivity (velocity spatial)
open ScalarPacket (Plus Primary)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε K : ℝ} (d : Input P ε)

def signed (W : Word) (σ : Sign) : Amplitude :=
  fun z => (W.amplitude d σ z : ℂ)

theorem signed_bounded (W : Word) (σ : Sign) : Bounded (signed d W σ) := by
  obtain ⟨C,hC⟩ := SmoothProfile.control W
  have hh : Continuous (W.amplitude d σ) := by
    refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨x,w⟩
    exact (hC.smooth _ (d.state_mem σ w x)).continuousAt.comp
      (d.state_smooth σ).continuous.continuousAt
  refine ⟨(Complex.continuous_ofReal.comp hh).measurable,C,hC.pos.le,?_⟩
  rintro ⟨x,w⟩
  rw [signed,Complex.norm_real]
  exact hC.value _ (d.state_mem σ w x)

theorem speed_eq (σ : Sign) : signed d ScalarPacket.speed σ = speed d σ := by
  funext ⟨x,w⟩
  exact congrArg Complex.ofReal (d.prepared.c_profile σ w x)

theorem velocity_eq (σ : Sign) : signed d ScalarPacket.lapse σ = velocity d.g d.u σ := by
  funext ⟨x,w⟩
  exact congrArg Complex.ofReal (d.prepared.r_expansion σ w x 0).1

theorem spatial_eq (σ : Sign) (j : Fin 3) : signed d (ScalarPacket.defect j) σ = spatial d.u σ j := by
  funext ⟨x,w⟩
  exact congrArg Complex.ofReal (d.prepared.r_expansion σ w x j).2

theorem c_reflect (x : Space) (w : Sphere) :
    Inversion.c d.g d.u minus (x,-w) = Inversion.c d.g d.u plus (x,w) := by
  rw [d.prepared.c_eq,d.prepared.c_eq,(d.prepared.minus_fields (-w) x).1,
    (d.prepared.plus_fields w x).1,neg_neg]

theorem q_reflect (x : Space) (w : Sphere) (j : Fin 3) :
    Inversion.q d.u minus (x,-w) j = -Inversion.q d.u plus (x,w) j := by
  rw [Inversion.q_entry,Inversion.q_entry]
  simp only [Optical.Dx,Inversion.p,Optical.NormalData.signed_minus,
    Optical.NormalData.signed_plus,neg_neg,fderiv_fun_neg,neg_apply]

variable {d} (h : Plus d K)
include h

theorem signed_core (W : Word) (hw : W = ScalarPacket.speed ∨ ∃ i : Primary, W = i.word)
    {c : ℂ} (hc : ‖c‖ = 1)
    (he : ∀ x w, conj (signed d W minus (x,-w)) = c * signed d W plus (x,w))
    (σ : Sign) : Core d σ (signed_bounded d W σ) (K * W.V ε) := by
  have hp : Core d plus (signed_bounded d W plus) (K * W.V ε) :=
    h.estimate W hw (signed_bounded d W plus)
  rcases Optical.NormalData.signs σ with rfl|rfl
  · exact hp
  exact minus_core hc he hp

theorem realize_signed (W : Word) (hw : W = ScalarPacket.speed ∨ ∃ i : Primary, W = i.word)
    {c : ℂ} (hc : ‖c‖ = 1)
    (he : ∀ x w, conj (signed d W minus (x,-w)) = c * signed d W plus (x,w))
    (σ : Sign) : Realizes d σ (signed d W σ) (K * W.V ε) :=
  ⟨_,extend (signed_core h W hw hc he σ)
    (mul_nonneg (zero_le_one.trans h.one) (d.small.1.le.trans (W.size d.small).1))⟩

theorem scalar_core (σ : Sign) : Core d σ Symbol.one.bounded K := by
  have hp : Core d plus Symbol.one.bounded K := by
    have hh := h.estimate ScalarPacket.one (Or.inr ⟨.scalar,rfl⟩)
    rw [ScalarPacket.one_eq,ScalarPacket.one_size,mul_one] at hh
    exact hh Symbol.one.bounded
  rcases Optical.NormalData.signs σ with rfl|rfl
  · exact hp
  exact minus_core (c := 1) (by simp) (fun _ _ => by simp [Symbol.one]) hp

end Curvature.Initial.PacketReflection
