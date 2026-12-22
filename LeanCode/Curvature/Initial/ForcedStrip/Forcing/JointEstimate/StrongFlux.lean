import Curvature.Initial.ForcedStrip.FirstNormal.Half.Scale
import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.Defects
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.OrderZero
import Curvature.Initial.ForcedStrip.Forcing.Calculus
import Curvature.Initial.ForcedStrip.Forcing.Estimates

/-!
# The two divergences with second-norm inputs

Lemma 49.16 (`st:initial-angular:r-forcing`). Estimate the gradient
of k(N,N) by its two distinct terms. The two fourth-norm factors
produce the extra smallness in the derivative of the normal slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame length dV times ricciLength)
open Low (vectorSize kArray)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp magnitude leafH mixedH stripLp
  stripSup componentsH components mixedComponents)
open Phase (coordinate)
open FirstNormal.Bulk (Estimate W_continuous)
open VectorTrace.Elliptic (normal_length form_le linear_le)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

namespace JointEstimate

def kGradient (F : Phase) (g k : Field) (w : Sphere) (x : Ambient) :=
  F.tensorDLength g w (kArray k) x +
    2 * (magnitude g (kArray k) x * F.vectorDLength g w (F.N g w) x)

def kFlux (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  F.nScalar g w (F.kNN g k w) x • F.W w g d x

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "p" => F.dP g w (F.a g w)
local notation "K" => F.kNN g k w
local notation "Y" => bracket F g w d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M" => F.M₁ w g d
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

local notation "dk" => F.tensorDLength g w (kArray k)
local notation "U" => kFlux F g k w d
local notation "V" => etaFlux F g k w d
local notation "G₀" => kGradient F g k w

include H

theorem regular_NK (z : Sphere) : Regular (F.S z) (F.nScalar g z (F.kNN g k z)) :=
  H.inverse.regular_nScalar H.ambient (H.joint_kNN.restrict z)

theorem regular_kFlux : Regular S U :=
  FirstNormal.Half.regular_smul (regular_NK H w) (H.inverse.regular_W H.ambient d)

theorem tangent_kFlux (hx : x ∈ S) : F.du w x (U x) = 0 := by
  rw [kFlux,map_smul,FirstNormal.W_tangent H d hx,smul_zero]

theorem NK_bound (hx : x ∈ S) : |F.nScalar g w K x| ≤ G₀ x := by
  have hh := First.dK_le H hx (N x)
  rw [normal_length H hx,mul_one] at hh
  rw [F.nScalar_eq H.ambient.data.positive]
  exact hh

theorem eta_two : Estimate F g w 2 (vectorSize g V) (2 * A * M) := by
  have hc := (First.dk_two H w).add (FirstTheta.Bounds.ricci H w) (by norm_num)
  have he := hc.right (W_continuous H d)
  refine ⟨LapseMultipliers.size_continuous H (Joint.smooth_flux H d).continuousOn,?_⟩
  rw [two_mul]
  exact he.compare (v := vectorSize g V) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ hx => Joint.flux_le H d hx)

include hsmall

theorem kGradient_two (z : Sphere) :
    Estimate F g z 2 (kGradient F g k z) (3 * A) := by
  have ht := ((FirstNormal.Bulk.k_four H z).product (FirstNormal.Bulk.dN_four H z)).scale 2
  simp only [Nat.cast_ofNat] at ht
  have hu := (First.dk_two H z).add ht (by norm_num)
  have h₀ : A ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have hh : A*A ≤ A := mul_le_of_le_one_left zero_le h₀
  exact ⟨hu.continuous,hu.bound.trans ((add_le_add le_rfl (mul_le_mul_right hh _)).trans_eq
    (by ring))⟩

theorem kFlux_two : Estimate F g w 2 (vectorSize g U) (3 * A * M) := by
  have hv := (kGradient_two H hsmall w).right (W_continuous H d)
  refine ⟨LapseMultipliers.size_continuous H (regular_kFlux H d).smooth.continuousOn,?_⟩
  refine hv.compare (v := vectorSize g U) (fun _ _ => Real.sqrt_nonneg _) ?_
  intro x hx
  rw [vectorSize,kFlux,LapseMultipliers.length_smul (H.ambient.data.positive x)]
  exact mul_le_mul_of_nonneg_right (NK_bound H hx) (Real.sqrt_nonneg _)

theorem kFlux_negative :
    Negative F w (F.divP g w U) (C * 36 * (2 * (3 * A * M))) := by
  have hu := regular_kFlux H d
  exact ⟨(divP_smooth H hu).continuousOn,(divergence_L2_mixed H hu
    (fun _ hx => tangent_kFlux H d hx) hsmall).trans
      (mul_le_mul_right (First.mixed_two H hsmall (kFlux_two H hsmall d)) _)⟩

theorem eta_negative :
    Negative F w (F.divP g w V) (C * 36 * (2 * (2 * A * M))) := by
  have hu := Joint.regular_flux H d
  exact ⟨(divP_smooth H hu).continuousOn,(divergence_L2_mixed H hu
    (fun _ hx => Joint.flux_tangent H d hx) hsmall).trans
      (mul_le_mul_right (First.mixed_two H hsmall (eta_two H d)) _)⟩

theorem defects_negative :
    Negative F w (defects F g k w d) (4 * (24 * C * A * M)) :=
  ⟨(defects_two H d).continuous,MixedEstimate.negative_strip H hsmall (defects_two H d)⟩

end JointEstimate
end Curvature.Initial.ForcedStrip.Forcing
