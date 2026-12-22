import Curvature.Optical.Massive.Graph.Equivalent
import Curvature.Optical.Massive.Graph.Interpolation

/-!
# Area graph estimates and the two inverse shifts

For `st:fd110-1:graph`, lift the inverse from the area pivot to the
graph norm, and apply the abstract adjoint theorem to the two signs.
Interpolation between the pivot and graph gives the two half-order
bounds in the chart.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X hSize)
open Sobolev (L2Class Hs Gradient axis)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η}

local notation "V" => Area P.toPlane W
local notation "G" => D.gradGraph P.toPlane
local notation "Tc" => LinearPMap.closure (D.core P.toPlane)

def endpointCost (C : ℝ) : ℝ := max 12 (2+4*C)

def graphCost (C : ℝ) : ℝ := max (4*endpointCost C) (halfCost (endpointCost C))

theorem endpoint_ge : 12 ≤ endpointCost C := le_max_left _ _

theorem graphCost_ge : 4*endpointCost C ≤ graphCost C := le_max_left _ _

theorem graphCost_one : 1 ≤ graphCost C := by
  linarith [endpoint_ge (C := C),graphCost_ge (C := C)]

namespace Models

variable (M : Models D P C) (hd : D.Clifford)

include M hd in
theorem graph_bounds (u : G) :
    (graphCost C)⁻¹ * ‖u‖ ≤ ‖D.include₁ P.toPlane u‖ + ‖operator D P u‖ ∧
    ‖D.include₁ P.toPlane u‖ + ‖operator D P u‖ ≤ graphCost C * ‖u‖ := by
  have hc : 4 * (2+4*C) ≤ graphCost C :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 4)).trans graphCost_ge
  have hpos : 3 ≤ graphCost C := by linarith [endpoint_ge (C := C),graphCost_ge (C := C)]
  constructor
  · rw [inv_mul_le_iff₀ (by linarith : 0 < graphCost C)]
    exact (M.graph_le hd u).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  · exact (add_le_add (include_le u) (operator_le hd u)).trans
      ((by ring : ‖u‖ + 2 * ‖u‖ = 3 * ‖u‖).trans_le
        (mul_le_mul_of_nonneg_right hpos (norm_nonneg _)))

include M in
theorem half (u : V) :
    hSize (1/2) (𝓕 (read P u) : L2Class 2 W) ≤
      ENNReal.ofReal (graphCost C) * D.HsSize P.toPlane hd.metric (1/2) u ∧
    D.HsSize P.toPlane hd.metric (1/2) u ≤
      ENNReal.ofReal (graphCost C) * hSize (1/2) (𝓕 (read P u) : L2Class 2 W) := by
  have hc : 2 ≤ endpointCost C := by linarith [endpoint_ge (C := C)]
  have he := D.compare_half P.toPlane hd.metric (read P) (M.lift hd)
    (by linarith : 1 ≤ endpointCost C)
    (fun z => (read_le P z).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    (fun z => (unread_le P z).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    (fun z => (M.lift_le hd z).trans (mul_le_mul_of_nonneg_right endpoint_ge (norm_nonneg _)))
    (fun z => (M.unlift_le hd z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (M.lift_apply hd) u
  have hh : ENNReal.ofReal (halfCost (endpointCost C)) ≤ ENNReal.ofReal (graphCost C) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact ⟨he.1.trans (mul_le_mul_left hh _),he.2.trans (mul_le_mul_left hh _)⟩

include M in
theorem mem_half (u : V) :
    u ∈ D.Hs P.toPlane hd.metric (1/2) ↔
      read P u ∈ Set.range (Hs.physical (show (0:ℝ) ≤ 1/2 by norm_num)) := by
  have hc : 2 ≤ endpointCost C := by linarith [endpoint_ge (C := C)]
  exact D.mem_half_iff P.toPlane hd.metric (read P) (M.lift hd)
    (by linarith : 1 ≤ endpointCost C)
    (fun z => (read_le P z).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    (fun z => (unread_le P z).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    (fun z => (M.lift_le hd z).trans (mul_le_mul_of_nonneg_right endpoint_ge (norm_nonneg _)))
    (fun z => (M.unlift_le hd z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (M.lift_apply hd) u

variable {c : ℂ} (S : Shifted D P 0 1 c)

def inverse : V →L[ℂ] G := M.gradient.graphMap.comp S.area.symm.toContinuousLinearMap

def pivotInverse : V →L[ℂ] V := (D.include₁ P.toPlane).comp (M.inverse S)

theorem pivot_eq (z : V) : M.pivotInverse S z = write P zero_le_one (S.area.symm z) := rfl

theorem inverse_le (z : V) : ‖M.inverse S z‖ ≤ graphCost C * ‖z‖ := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (M.gradient.bound 0)
  have he : 4 * (2+4*C) ≤ graphCost C :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 4)).trans graphCost_ge
  exact (M.gradient.graphMap_le (S.area.symm z)).trans
    ((mul_le_mul_of_nonneg_left (S.inverse_le z) (by positivity : 0 ≤ 2+4*C)).trans
      ((by ring : (2 + 4*C) * (4 * ‖z‖) = 4 * (2+4*C) * ‖z‖).trans_le
        (mul_le_mul_of_nonneg_right he (norm_nonneg _))))

include hd in
theorem inverse_graph (z : V) : (M.pivotInverse S z,z) ∈ (shift Tc c).graph := by
  have hg := S.shift_graph hd (S.area.symm z)
  rw [S.area.apply_symm_apply] at hg
  exact hg

include hd in
theorem inverses : (M.pivotInverse M.plus).adjoint = M.pivotInverse M.minus :=
  Shift.inverses (D.dense_core P.toPlane) (hd.core_formalAdjoint P.toPlane) _ _
    (M.inverse_graph hd M.plus) (M.inverse_graph hd M.minus)

include hd in
theorem inverse_plus (z : V) :
    D.B P.toPlane (hd.closable P.toPlane) (M.selfAdjoint hd).2.2.1 z = M.pivotInverse M.plus z := by
  let S := shift Tc Complex.I
  obtain ⟨u,hu,hu'⟩ := S.mem_graph_iff.mp
    (D.M_B P.toPlane (hd.closable P.toPlane) (M.selfAdjoint hd).2.2.1 z)
  obtain ⟨v,hv,hv'⟩ := S.mem_graph_iff.mp (M.inverse_graph hd _ z)
  exact hu.symm.trans ((congrArg Subtype.val
    ((M.selfAdjoint hd).2.2.1.1 (hu'.trans hv'.symm))).trans hv)

end Models
end Curvature.Optical.Massive.Graph
