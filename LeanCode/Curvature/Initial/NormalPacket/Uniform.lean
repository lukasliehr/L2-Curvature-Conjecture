import Curvature.Initial.NormalPacket.Zero

/-!
# Uniform constants for all orthogonal axes

Use the defect estimate from the given cutoff and annular tuple.
The selected scale has the original threshold and the two
additional radius-independent smallness conditions.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.NormalPacket
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)
open SelectedStrip (Preparation)
open Continuity (Na area leafSup incoming_prefix)
open NormalLapseEstimate (Nq L)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

variable (P : Preparation p)

def threshold (CD : ℝ) :=
  min P.threshold (min (NormalLapseEstimate.threshold P.Cp CD / P.D₀^2) (P.D₀^5)⁻¹)

def constant (CD : ℝ) := 2 * NormalLapseEstimate.constant P.Cp CD

variable {CD : ℝ}

theorem threshold_mem (hc : 1 ≤ CD) : threshold P CD ∈ Ioc (0:ℝ) P.threshold := by
  have hd := zero_lt_one.trans_le P.witness.D_one
  have ht := NormalLapseEstimate.threshold_pos P.Cp hc
  exact ⟨lt_min P.threshold_pos (lt_min (div_pos ht (by positivity)) (by positivity)),
    min_le_left _ _⟩

theorem constant_one (hc : 1 ≤ CD) : 1 ≤ constant P CD :=
  one_le_mul_of_one_le_of_one_le one_le_two (NormalLapseEstimate.constant_one P.Cp hc)

theorem at_size (hc : 1 ≤ CD)
    (hdef : ∀ D : CutoffInput p, ∀ x, Annulus.defectLength D.g D.k x ≤ CD * D.d.η.toReal)
    (D : CutoffInput p) (hs : D.d.η.toReal ≤ threshold P CD)
    (U : Member P D) : Statement P D U (constant P CD) := by
  rcases (show 0 ≤ D.d.η.toReal from ENNReal.toReal_nonneg).eq_or_lt with hz | hp
  · exact zero U hz.symm _
  obtain ⟨hl,hu⟩ := le_min_iff.mp hs
  obtain ⟨ht,h₅⟩ := le_min_iff.mp hu
  have hd := zero_lt_one.trans_le P.witness.D_one
  have hτ : P.D₀^2 * D.d.η.toReal ≤ NormalLapseEstimate.threshold P.Cp CD :=
    (le_div_iff₀' (by positivity)).mp ht
  intro Q hQ
  let H := P.trial D hl hp U Q hQ
  have hD := SpatialImprovement.defect hQ D (hdef D) 2 (U.member Q hQ).graph.solution.f
  exact of_result (NormalLapseEstimate.estimate H hc hD hτ)
    (NormalLapseEstimate.constant_one P.Cp hc) hp.le P.witness.D_one h₅

theorem uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε₀ ∈ Ioc (0:ℝ) P.threshold,
      ∀ D : CutoffInput p, D.d.η.toReal ≤ ε₀ →
        ∀ U : Member P D, Statement P D U C := by
  obtain ⟨CD,_,_,hc,_,_,hd⟩ := Annulus.Auxiliary.auxiliary p
  exact ⟨constant P CD,constant_one P hc,threshold P CD,threshold_mem P hc,
    at_size P hc (fun D => (hd D).pointwise)⟩

end Curvature.Initial.NormalPacket
