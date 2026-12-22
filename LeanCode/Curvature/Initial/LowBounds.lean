import Curvature.Initial.LowBounds.Result
import Curvature.Initial.StripSelection.Basic
import Curvature.Initial.SelectedStrip

/-!
# Spatial estimates for the selected incoming graph

Lemma `st:fd062-2:low`. Use the original graph threshold at every
positive size. The auxiliary frames may be chosen independently at
each direction and need no parameter derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LowBounds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  gradA cartesian scalarGrad Na projection covVector length frame)
open SpatialBounds (partialLength vLength vSharp DqLength NvLength thetaSize firstLength secondLength)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (stripLp stripSup leafLp timeSup mixedLp mixedH magnitude)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation Datum)
open StripSelection (Frame phase)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The constants and the threshold are uniform over all families
of selected graphs and all choices of axes. -/
theorem selected (P : Preparation p) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (hp : 0 < D.d.η.toReal)
    (U : Strip.Uniform D.d.η.toReal P.D₀ P.CL P.CG D.g D.k) (B : Frame) (w : Sphere) :
    Result (constant P.Cp P.CL P.CG) D.d.η.toReal D.g (phase U B) w :=
  result (F := phase U B) (w := w) (P.trial D hs hp U (B.Q w) (B.orthogonal w))
    (fun _ _ => rfl) ((U.member (B.Q w) (B.orthogonal w)).bounds 2
      (right_mem_Icc.mpr (by norm_num)))

theorem uniform (P : Preparation p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ δ ∈ Ioc (0:ℝ) P.threshold,
      ∀ D : CutoffInput p, D.d.η.toReal ≤ δ → 0 < D.d.η.toReal →
        ∀ (U : Strip.Uniform D.d.η.toReal P.D₀ P.CL P.CG D.g D.k) (B : Frame) (w : Sphere),
          Result C D.d.η.toReal D.g (phase U B) w :=
  ⟨_,constant_one P.Cp P.CL P.CG,P.threshold,⟨P.threshold_pos,le_rfl⟩,selected P⟩

/-- A prescribed orthogonal basis in the chosen direction extends
to admissible frames without any smoothness condition on the choice. -/
theorem extend_basis {P : Preparation p} (D : Datum P) {Q : Mat 3} (hQ : D.basis Q) :
    ∃ B : Frame, B.Q D.w = Q := by
  classical
  let R := fun w : Sphere => if w = D.w then Q else Frame.standard.Q w
  have hh (w : Sphere) : (R w)ᵀ * R w = 1 ∧ euclideanOperator (R w) (axis 2) = w.val := by
    by_cases hw : w = D.w
    · subst w
      simpa only [R,if_true] using And.intro hQ.1 hQ.2
    simpa only [R,if_neg hw] using And.intro (Frame.standard.orthogonal w) (Frame.standard.last w)
  exact ⟨⟨R,fun w => (hh w).1,fun w => (hh w).2⟩,if_pos rfl⟩

/-- Spatial bounds and horizontal drift (`st:fd062-2:low`). The
pointwise coefficient list is the drift of the actual selected chart. -/
theorem low (P : Preparation p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ δ ∈ Ioc (0:ℝ) P.threshold,
      ∀ D : Datum P, 0 < D.ε → D.ε ≤ δ → ∀ {Q : Mat 3} (hQ : D.basis Q),
        ∃ B : Frame, B.Q D.w = Q ∧
          Result C D.ε D.g (phase D.uniform B) D.w ∧
          EqOn (components (phase D.uniform B) D.g D.w)
            (SelectedStrip.drift (rotate Q D.g) (D.graph hQ).solution.f
              (D.graph hQ).solution.dt) (box 2) := by
  refine ⟨_,constant_one P.Cp P.CL P.CG,P.threshold,⟨P.threshold_pos,le_rfl⟩,
    fun D hp hs Q hQ => ?_⟩
  obtain ⟨B,hB⟩ := extend_basis D hQ
  subst Q
  refine ⟨B,rfl,selected P D.input hs hp D.uniform B D.w,fun _ hz => ?_⟩
  exact component_eq (F := phase D.uniform B) (w := D.w) (D.trial hQ hp) (fun _ _ => rfl) hz

end Curvature.Initial.LowBounds
