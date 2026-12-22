import Curvature.Initial.HorizontalDerivatives.Complex
import Curvature.Initial.HorizontalDerivatives.Matrix

/-!
# Projection onto the two horizontal coordinates

This bounded map requires no variable multipliers. It uses
the fixed rotation chosen for the given leaf.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open HorizontalCalculus (Mult Scalar row_eq total total_nonneg)
open ForcedStrip.Leaf (Charts Acts)
open Horizontal.FourierDerivative (derivative part)
open IncomingMultipliers (embed)

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)

variable {b : ℝ}

def component (F : Phase) (w : Sphere) (b : ℝ) (i : Fin 2) :
    Row (Fin 3) b →L[ℂ] Horizontal b :=
  ∑ j : Fin 3, (entry F w i j : ℂ) • ContinuousLinearMap.proj j

theorem component_eq (i : Fin 2) (z : Row (Fin 3) b) :
    component F w b i z = ∑ j, (entry F w i j : ℂ) • z j := by
  rw [component,sum_apply]
  rfl

theorem entry_le (F : Phase) (w : Sphere) (i : Fin 2) (j : Fin 3) :
    ‖(entry F w i j : ℂ)‖ ≤ 1 := by
  have he : ((F.Q w)ᵀ)ᵀ * (F.Q w)ᵀ = 1 := by
    rw [Matrix.transpose_transpose,mul_eq_one_comm]
    exact F.orthogonal w
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le (euclideanOperator (F.Q w)ᵀ (axis j)) i.castSucc).trans_eq
    ((Local.norm_map he _).trans (Sobolev.norm_axis _))

theorem component_bound (i : Fin 2) (z : Row (Fin 3) b) :
    ‖component F w b i z‖ₑ ≤ rowSize z := by
  rw [component_eq,rowSize]
  exact (enorm_sum_le ..).trans (Finset.sum_le_sum fun j _ => by
    rw [enorm_smul,← ofReal_norm (entry F w i j : ℂ)]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (entry_le F w i j)))

theorem component_rep {V : CVec} {z : Row (Fin 3) b}
    (hz : RepresentsC F w s V z) (i : Fin 2) :
    Represents (horizontal F w s V i) (component F w b i z) := by
  rw [component_eq]
  exact Represents.sum hz (fun j => (entry F w i j : ℂ))

def projectRow (F : Phase) (w : Sphere) (b : ℝ) : Row (Fin 3) b →L[ℂ] Row (Fin 2) b :=
  ContinuousLinearMap.pi (component F w b)

theorem project_bound (z : Row (Fin 3) b) : rowSize (projectRow F w b z) ≤ 2 * rowSize z := by
  rw [rowSize,Fin.sum_univ_two,two_mul]
  exact add_le_add (component_bound 0 z) (component_bound 1 z)

include h in
theorem project_charts {V : CVec} (hv : SmoothRow F w s V) {z : Row (Fin 3) b}
    (hz : RepresentsC F w s V z) : Charts (horizontal F w s V) (projectRow F w b z) :=
  ⟨horizontal_smooth h hv,component_rep hz⟩

end Curvature.Initial.HorizontalDerivatives
