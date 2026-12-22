import Curvature.Initial.NormalLapseEstimate.Pullback

/-!
# Pointwise scalar remainder in the graph

Lemma 55.3 (`st:fd069-2:differentiated`). Apply the differentiated
lapse estimate directly at the actual leaf. Use the orthogonal
decomposition of da to combine the two quadratic lapse terms.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open SpatialBounds (DvLength)

def low (c : ℝ) (g k : Field) (f dt : Label → ℝ) (w : Label) :=
  thetaSize c g f dt w + vLength c g f dt w + tensorLength g k (Φ f w)

def high (c : ℝ) (g k : Field) (f dt : Label → ℝ) (w : Label) :=
  2 * DvLength c g f dt w + DqLength c g f dt w + thetaLength c g f dt w +
    R₀ g k f w + (thetaSize c g f dt w ^ 2 + gradLength c g f dt w ^ 2 + tensorLength g k (Φ f w)^2)

open LapseBridge (ambient tensor levels chart phase X N X_eq mem before)
open PrefixTilt.Model (fr ortho)
open LocalLevels (lapse dP)
variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "k'" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "aM" => LocalLevels.lapse (ambient H) (phase H)
local notation "vM" => LocalLevels.dP (ambient H) (phase H) aM
local notation "qM" => LocalLevels.q (ambient H) (phase H)
variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

include hs

theorem remainder :
    |LapseBridge.h₁ H s y| ≤
      700 * low c' g' k' f' dt' (s,y) * high c' g' k' f' dt' (s,y) := by
  let D := levels H
  let x := LapseBridge.leaf H (before H hs) y
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  have hp := mem H (before H hs) y
  have ha := lapse_bounds H hs y
  have hh := D.normal_lapse_bound (tensor H) (LapseBridge.k_regular H) s x ha.1 ha.2
  have hl := hessian_le D s x
  have hk := tensor_eq (chart H) hp
  have ht := derivative_eq (chart H) hp
  have hr := ricci_eq (chart H) hp
  change D.metric.tensorNorm (Tensor.ofFormField (tensor H) (X H s y)) =
    tensorLength g' k' (X H s y) at hk
  change D.metric.tensorNorm (Tensor.covariantDerivative (finBasis ℝ Ambient)
    D.metric.toSmoothMetric (Tensor.ofFormField (tensor H)) (X H s y)) =
    derivativeLength g' k' (X H s y) at ht
  change D.metric.tensorNorm (D.metric.ricciJetTensor 0 (X H s y)) =
    ricciLength g' (X H s y) at hr
  have hq : qM (X H s y) = Na c' g' f' dt' (s,y) :=
    (LapseRecovery.Model.q_eq (chart H) hp).trans (LapseBridge.p_eq H hs y)
  have he : x.val = X H s y := rfl
  dsimp only at hh
  rw [he,theta_eq H hs y,v_eq H hs y,hk,dq_eq H hs y,gradient_theta_eq H hs y,ht,hr,hq] at hh
  rw [he,dv_eq H hs y] at hl
  have hsq := LapseRecovery.v_square H.toNormalizedPrefix (show (s,y) ∈ box b from ⟨hs,trivial⟩)
  have heq : vLength c' g' f' dt' (s,y)^2 + |Na c' g' f' dt' (s,y)|^2 =
      gradLength c' g' f' dt' (s,y)^2 := by rw [sq_abs,hsq,sub_add_cancel]
  refine hh.trans ?_
  rw [X_eq H hs,add_assoc (_ ^ 2) (_ ^ 2) (|_|^2),heq,← mul_add]
  unfold low high R₀
  have hpos : 0 ≤ low c' g' k' f' dt' (s,y) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hpos)
  linarith only [hl]

end Curvature.Initial.NormalLapseEstimate
