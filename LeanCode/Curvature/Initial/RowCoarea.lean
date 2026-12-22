import Curvature.Initial.RowCoarea.Area

/-!
# Coarea with the actual cap level measures

For `st:fd084-1:integrate-row`, the smooth phase in the cap pair
supplies a regular level at every point. The disintegration uses
the cap volume and cap level measures without replacing the support
or restricting to a subfamily of graph levels.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowCoarea
open Angular (Sphere Space)
open Parabolic.Graph (Plane)
open StructuredSymbol (Pair)
open DiagonalCaps (Patch Geometry levelArea_unique)
open RowFields (regular)
local notation "I" => 𝓘(ℝ,Space)
local notation "J" => 𝓘(ℝ,Plane)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair) (w : Sphere) {H : Space → ℝ≥0∞}

theorem slice_eq (H : Space → ℝ≥0∞) (s : ℝ) :
    (∫⁻ y : P.G.level w s, H y.val * ENNReal.ofReal ((regular P).a w y.val)
      ∂(regular P).area w s) =
      ∫⁻ y : P.G.level w s, ENNReal.ofReal (P.G.a w y.val) * H y.val ∂P.G.area w s := by
  rw [area P w s]
  exact lintegral_congr fun _ => mul_comm _ _

theorem coarea (h : Measurable H) :
    (∫⁻ x, H x ∂P.G.volumeG) =
      ∫⁻ s, ∫⁻ y : P.G.level w s, ENNReal.ofReal (P.G.a w y.val) * H y.val ∂P.G.area w s := by
  rw [P.G.volume_eq]
  exact ((regular P).coarea w h).trans (lintegral_congr (slice_eq P w H))

theorem measurable_section (h : Measurable H) :
    Measurable (fun s => ∫⁻ y : P.G.level w s,
      ENNReal.ofReal (P.G.a w y.val) * H y.val ∂P.G.area w s) := by
  have hh := (((regular P).regularLevel w).coarea (EuclideanSpace.basisFun (Fin 3) ℝ) h).1
  simp only [(regular P).coarea_area,(regular P).coarea_lapse] at hh
  exact (congrArg Measurable (funext (slice_eq P w H))).mp hh

end Curvature.Initial.RowCoarea
