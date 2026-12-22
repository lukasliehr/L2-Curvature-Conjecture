import Curvature.Initial.PacketReflection.Basic
import Curvature.Initial.PhysicalVelocity.Kernel

/-!
# Restriction of scalar packet bounds to the annular inverse core

The weak Cartesian gradient of an H¹ output has the norm of
its weighted Fourier transform. This is precisely the gradient
norm used by the energy-space inclusion in the coercive inverse.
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

open PacketReflection (Realizes Result)
open Inversion (Sign Amplitude p)
open FIO.Coercivity (AnnularBound radial_core transform_radial differentiated_norm differentiated)
open Sobolev (Hs)
open Fourier.Normalization (gradient_norm)

variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}
variable {σ : Sign} {b : Amplitude}

theorem annular (H : Realizes D σ b K) : AnnularBound (p D.u σ) b K := by
  obtain ⟨hb,T,hT⟩ := H
  intro f
  have hh := hT.derivative _ _ (radial_core f)
  obtain ⟨v,hv⟩ := hh.one
  rw [Lp.toLp_coeFn] at hv
  refine ⟨v,?_,?_,?_⟩
  · rw [hv]
    have he := hT.agrees (Bounds.annular f)
    rw [WordDerivatives.T_eq] at he
    exact he
  · rw [hv]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT.norm (norm_nonneg _))
  obtain ⟨G,hG,hg⟩ := hh.class_gradient
  rw [Lp.toLp_coeFn] at hG
  rw [← differentiated_norm]
  have hr := transform_radial v
  change ⇑(differentiated v) =ᵐ[volume]
    fun ξ => ‖ξ‖ • FIO.frequency (Hs.physical zero_le_one v) ξ at hr
  rw [hv] at hr
  have hm := (Lp.memLp (differentiated v)).ae_eq hr
  rw [Lp.norm_def,eLpNorm_congr_ae hr,toReal_eLpNorm hm.1]
  exact (gradient_norm hG).symm.trans_le hg

theorem mass (H : Result D K) (σ : Sign) :
    AnnularBound (p D.u σ) PhysicalVelocity.one K := by
  obtain ⟨T,ht,_⟩ := H.one σ
  exact annular (D := D) (σ := σ) ⟨Symbol.one.bounded,T,ht⟩

theorem velocity (H : Result D K) (σ : Sign) :
    AnnularBound (p D.u σ) (FIO.Coercivity.velocity D.g D.u σ) (K*ε) :=
  annular (H.velocity σ)

theorem spatial (H : Result D K) (σ : Sign) (j : Fin 3) :
    AnnularBound (p D.u σ) (FIO.Coercivity.spatial D.u σ j) (K*ε) :=
  annular (H.spatial σ j)

end Curvature.Initial.ScalarPacket
