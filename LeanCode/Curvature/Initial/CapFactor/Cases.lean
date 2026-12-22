import Curvature.Initial.CapFactor.Basic

/-!
# The four applications of the normalized cap tests
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

variable (h : CapTests.Tests P K Cco cT)
include h

theorem left : ∃ A, Data P P.pair.left P.pair.right P.b P.D P.E K Cco cT A := by
  obtain ⟨A,hA⟩ := h.left_matrix
  exact ⟨A,P.size,P.nonneg,h.size,h.one_le,h.coarea_pos,h.transverse_pos,P.b_smooth,
    P.S1_b,h.left_S2,P.S3_b,h.left_C2,h.hessian,hA⟩

theorem right : ∃ A, Data P P.pair.right P.pair.left P.c P.D P.E K Cco cT A := by
  obtain ⟨A,hA⟩ := h.right_matrix
  exact ⟨A,P.size,P.nonneg,h.size,h.one_le,h.coarea_pos,h.transverse_pos,P.c_smooth,
    P.S1_c,h.right_S2,P.S3_c,h.right_C2,h.hessian,hA⟩

theorem left_one : ∃ A, Data P P.pair.left P.pair.right (Symbol.one P.G.R₀) 1 0 K Cco cT A := by
  obtain ⟨A,hA⟩ := h.left_matrix
  refine ⟨A,le_rfl,le_rfl,zero_le_one,h.one_le,h.coarea_pos,h.transverse_pos,?_,
    StructuredSymbol.one_S1 _,StructuredSymbol.one_S2 h.left_C1,StructuredSymbol.one_S3 _,
    h.left_C2,h.hessian,hA⟩
  simp only [show (Symbol.one P.G.R₀).value = fun _ => 1 by funext z; simp]
  exact contMDiff_const

theorem right_one : ∃ A, Data P P.pair.right P.pair.left (Symbol.one P.G.R₀) 1 0 K Cco cT A := by
  obtain ⟨A,hA⟩ := h.right_matrix
  refine ⟨A,le_rfl,le_rfl,zero_le_one,h.one_le,h.coarea_pos,h.transverse_pos,?_,
    StructuredSymbol.one_S1 _,StructuredSymbol.one_S2 h.right_C1,StructuredSymbol.one_S3 _,
    h.right_C2,h.hessian,hA⟩
  simp only [show (Symbol.one P.G.R₀).value = fun _ => 1 by funext z; simp]
  exact contMDiff_const

end Curvature.Initial.CapFactor
