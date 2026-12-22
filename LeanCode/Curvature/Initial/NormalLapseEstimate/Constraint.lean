import Curvature.Initial.NormalLapseEstimate.Pullback
import Curvature.Initial.FluxDerivative.Components
import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.Defects

/-!
# Constraint contribution to the differentiated equation

Lemma 55.3 (`st:fd069-2:differentiated`). Measure the two derivatives
of the defects in the original metric. The derivative of the normal
argument of the momentum defect is the sole acceleration term.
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


open ForcedStrip.VectorTrace.Elliptic (linear_le)
open Continuity (length)
open Annulus (covJLength dELength jLength)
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

theorem FD_eq :
    LapseBridge.FD H s y =
      Annulus.covJ g' k' (X H s y) (N H (X H s y)) (N H (X H s y)) +
      (1/2:ℝ) * fderiv ℝ (Annulus.E g' k') (X H s y) (N H (X H s y)) +
      ⟪Annulus.J g' k' (X H s y),(levels H).alpha (X H s y)⟫ := by
  have hx := mem H (before H hs) y
  have hh := ((levels H).constraint_source (tensor H) (LapseBridge.k_regular H) hx).symm.trans
    (FluxDerivative.divergence_eq H hx (N H (X H s y)))
  rw [FluxDerivative.divK_eq H hx] at hh
  unfold LapseBridge.FD
  unfold LapseBridge.g LapseBridge.k LapseBridge.N at *
  linarith only [hh]

theorem FD_le (hD : Defect b ε g' k' f' CD) :
    |LapseBridge.FD H s y| ≤ defectSize g' k' f' (s,y) +
      2 * CD * ε * vLength c' g' f' dt' (s,y) := by
  have hp := (LapseBridge.smoothData H).positive (X H s y)
  have hn := FluxDerivative.normal_length H hs y
  have hc := ForcedStrip.Forcing.JointEstimate.covJ_le g' k' (X H s y)
    (N H (X H s y)) (N H (X H s y)) hp
  have he := linear_le hp (fderiv ℝ (Annulus.E g' k') (X H s y)) (N H (X H s y))
  have hj : |⟪Annulus.J g' k' (X H s y),(levels H).alpha (X H s y)⟫| ≤
      jLength g' k' (X H s y) * length (g' (X H s y)) ((levels H).alpha (X H s y)) :=
    linear_le hp (innerSL ℝ (Annulus.J g' k' (X H s y))) _
  have hd : jLength g' k' (X H s y) ≤ CD * ε := by
    rw [X_eq H hs]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
        (hD _ (show (s,y) ∈ box b from ⟨hs,trivial⟩)))
  have hb := hj.trans (mul_le_mul hd (alpha_le H hs y) (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans hd))
  change |fderiv ℝ (Annulus.E g' k') (X H s y) (N H (X H s y))| ≤
    dELength g' k' (X H s y) * length (g' (X H s y)) (N H (X H s y)) at he
  unfold LapseBridge.g at hn
  rw [hn,mul_one,mul_one] at hc
  rw [hn,mul_one] at he
  rw [FD_eq H hs y,defectSize,← X_eq H hs y]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hc ?_))
    (hb.trans_eq (by ring)))
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans he

end Curvature.Initial.NormalLapseEstimate
