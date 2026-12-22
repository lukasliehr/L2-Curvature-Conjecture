import Curvature.Initial.FarPacket.Bundle
import Curvature.Initial.NearSupply
import Curvature.Initial.CoarseCenters

/-!
# Normalized symbol tests and fixed cap constants
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε B c Λ : ℝ} (D : Input P ε) (W : Word)

open StructuredSymbol (Symbol S1 S2 S3)

theorem normalized_cap {V : Word} (hv : V.V ε = W.V ε) (hV : cost P V ≤ profileCost P W)
    {A : Caps} (s : Side A) {G : Amplitude}
    (he : ∀ z, G z = (↑((W.V ε)⁻¹) : ℂ) * amplitude D V z) :
    s.CapBound D.geometry normalization (K P W A.C₀ A.c * profileCost P W) G := by
  intro f
  have hh : CompactPair.output s D.geometry G f =
      (W.V ε)⁻¹ • CompactPair.output s D.geometry (amplitude D V) f := by
    funext x
    rw [Pi.smul_apply,Complex.real_smul]
    exact scale_output D s (fun _ => (W.V ε)⁻¹) he f x
  have hk := zero_lt_one.trans_le (K_one P W A.C₀ A.c)
  have hp := pos D W
  change eLpNorm (CompactPair.output s D.geometry G f) 2 _ ≤ _
  rw [hh,eLpNorm_const_smul,Real.enorm_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (mul_le_mul_right (cap_mono D W s hV f) _).trans ?_
  rw [hv,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
    rw [mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one]
    exact le_mul_of_one_le_right hk.le (profile_one P W))) _

theorem bundle {V : Word} (hv : V.V ε = W.V ε) (hV : pack P V ≤ profileCost P W) :
    Nonempty (Bundle D W V) := by
  obtain ⟨b,hs,hb,_,_,h₁,h₃⟩ := (sizes D V).normalized
  have hc := (le_max_left (cost P V) (cost P (withA V))).trans hV
  have he (z) : b.value z = (↑((W.V ε)⁻¹) : ℂ) * amplitude D V z := by
    rcases z with ⟨x,w⟩
    rw [hb,hv,div_eq_inv_mul,Complex.ofReal_mul]
    rfl
  refine ⟨b,hs,he,?_,?_,?_⟩
  · intro w
    obtain ⟨v,hv',hh⟩ := h₁ w
    exact ⟨v,hv',hh.trans (ENNReal.ofReal_le_ofReal hc)⟩
  · intro w
    obtain ⟨q,hq,hh⟩ := h₃ w
    rw [hv] at hh
    exact ⟨q,hq,hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc D.small.1.le) (pos D W).le))⟩
  intro A s j hj
  interval_cases j
  · exact normalized_cap D W hv hc s fun z => by
      rw [StructuredSymbol.weighted,pow_zero,mul_one,he]
  exact normalized_cap D W (V := withA V) hv ((le_max_right ..).trans hV) s fun z => by
    rw [StructuredSymbol.weighted,pow_one,he,amp_withA,mul_assoc]

def left : Bundle D W W :=
  (bundle D W rfl ((le_max_left ..).trans (le_max_right ..))).some

def right : Bundle D W (withρ W) :=
  (bundle D W (V := withρ W) rfl ((le_max_right ..).trans (le_max_right ..))).some

def params (P : Parameters) (W : Word) (N : Partitions) (B : ℝ) : NearSupply.Parameters where
  C₀ := B
  c := N.C
  c₀ := N.margin^2/64
  c₁ := N.margin^2/2048
  c₂ := 8
  C₁ := P.C
  R₀ := 3/2
  K := K P W B N.C
  Cco := CapSupply.coCost B N.C
  Ctr := P.C
  cT := N.margin/4

end Curvature.Initial.FarPacket
