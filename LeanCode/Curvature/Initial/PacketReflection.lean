import Curvature.Initial.PacketReflection.Profile

/-!
# Reflection, closure and uniqueness for the scalar packet

For the reflection step of the scalar packet theorem, work on the
full bounded-frequency domain first. Both signs then admit unique
bounded complex-linear extensions. The scalar comparison holds on
the entire Hilbert space, and the weak derivative estimate uses
the exact radius domain for each of the six amplitudes.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology ComplexConjugate Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketReflection
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (D Bounded)
open GlobalGram (Operator Agrees)
open FIO (Scalar)
open ScalarAssembly (Symbol)
open ScalarSigns (reflect)
open Optical.NormalData (plus minus)
open Inversion (Sign Amplitude)
open ScalarPacket (Plus Primary)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε K : ℝ} {d : Input P ε} (h : Plus d K)
include h

theorem scalar_comparison (σ : Sign) (v : D) :
    |(ScalarAssembly.extended (d.phase.M σ v)).toReal^2 - ‖v.val‖^2| ≤
      1/4 * ‖v.val‖^2 := by
  have hp (f : D) := (scalar_core h plus f).2.mem
  have hh (f : D) :
      |(ScalarAssembly.extended (d.phase.M plus f)).toReal^2 - ‖f.val‖^2| ≤
        1/4 * ‖f.val‖^2 := by
    have hm : MemLp (d.phase.M plus f) 2 volume := hp f
    rw [ScalarAssembly.extended,toReal_eLpNorm hm.1]
    exact h.gram f
  rcases Optical.NormalData.signs σ with rfl|rfl
  · exact hh v
  rw [ScalarSigns.norm_eq]
  simpa only [ScalarSigns.norm_reflect] using hh (reflect v)

theorem gram {σ : Sign} {T : Operator} (he : Agrees d.phase σ Symbol.one.bounded T)
    (f : Scalar) : |‖T f‖^2 - ‖f‖^2| ≤ 1/4 * ‖f‖^2 := by
  have ht := GlobalGram.part_limit f
  have hu := (T.continuous.tendsto f).comp ht
  refine le_of_tendsto_of_tendsto ((hu.norm.pow 2).sub (ht.norm.pow 2)).abs
    (tendsto_const_nhds.mul (ht.norm.pow 2)) (.of_forall fun I => ?_)
  dsimp only [Function.comp_apply]
  rw [Lp.norm_def,eLpNorm_congr_ae (he _)]
  exact scalar_comparison h σ _

theorem result : Result d K := by
  refine ⟨fun σ => ?_,fun σ => ?_,fun σ => ?_,fun σ j => ?_⟩
  · obtain ⟨T,ht⟩ := extend (scalar_core h σ) (zero_le_one.trans h.one)
    exact ⟨T,ht,gram h ht.agrees⟩
  · have hh := realize_signed h ScalarPacket.speed (Or.inl rfl) (c := 1) (by simp)
      (fun x w => by rw [speed_eq,speed_eq,speed,speed,c_reflect,Complex.conj_ofReal,one_mul]) σ
    rwa [speed_eq,ScalarPacket.speed_size,mul_one] at hh
  · have hh := realize_signed h ScalarPacket.lapse (Or.inr ⟨.temporal,rfl⟩) (c := 1) (by simp)
      (fun x w => by
        rw [velocity_eq,velocity_eq,FIO.Coercivity.velocity,FIO.Coercivity.velocity,
          c_reflect,Complex.conj_ofReal,one_mul]) σ
    rwa [velocity_eq,ScalarPacket.lapse_size] at hh
  · have hh := realize_signed h (ScalarPacket.defect j) (Or.inr ⟨.spatial j,rfl⟩)
      (c := -1) (by simp) (fun x w => by
        rw [spatial_eq,spatial_eq,FIO.Coercivity.spatial,FIO.Coercivity.spatial,q_reflect,
          Complex.conj_ofReal,neg_one_mul]
        change ((-Inversion.q d.u plus (x,w) j - -w.val j : ℝ) : ℂ) = _
        rw [← Complex.ofReal_neg]
        congr 1
        ring) σ
    rwa [spatial_eq,ScalarPacket.defect_size] at hh

end Curvature.Initial.PacketReflection
