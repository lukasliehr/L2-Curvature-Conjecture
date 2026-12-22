import Curvature.Initial.TrialCurvature.Connection
import Curvature.Initial.PrefixTilt.Point

/-!
# Coefficient jets in the graph formula

All components here are measured in the rotated Cartesian frame.
The height Hessian and the derivative of the normal are first-order
terms in the majorant. In the weight identity W = q · N the letter
q denotes the graph conormal.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Parabolic.Graph (q point)
open ConnectionTrace (X_le shape_eq)

variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (m : GraphMeasures.Data b g f dt)
local notation "p" => Φ f w
local notation "θ" => thetaSize P.cap g f dt
local notation "δ" => gradLength P.cap g f dt
local notation "A" => IncomingCoefficients.A g f
local notation "Z" => lowerOrder P.cap g k f dt
local notation "R" => forcing P.cap g k f dt

local notation "N" => Parabolic.Graph.normal g f
local notation "NN" => GraphExtension.normal c g (plus f)

theorem weight_identity (g : Field) (f : Label → ℝ) (w : Label)
    (hg : (g (Φ f w)).PosDef) :
    weight g f w = ∑ j, q (slope f w) j * Parabolic.Graph.normal g f w j := by
  have hh := Parabolic.Graph.form_N hg (slope f w) (Parabolic.Graph.normal g f w)
  rw [Parabolic.Graph.normal,Parabolic.Graph.form_N_self hg] at hh
  have ht := congrArg (Parabolic.Graph.W (g (Φ f w)) (slope f w) * ·) hh
  rw [mul_one,mul_inv_cancel_left₀ (Parabolic.Graph.W_pos hg _).ne',real_inner_comm,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at ht
  exact ht

theorem weight_lower (m : GraphMeasures.Data b g f dt) (w : Label) : 1/2 ≤ weight g f w := by
  have he := (positive_matrix_bounds
    (Matrix.isHermitian_iff_isSymm.mp (m.definite (Φ f w)).isHermitian)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun v => by rw [← Parabolic.Graph.form_dot]; exact m.bounds _ _)).2.2 (q (slope f w))
  unfold weight Parabolic.Graph.W
  apply Real.le_sqrt_of_sq_le
  rw [Parabolic.Graph.form_dot]
  refine le_trans ?_ he.1
  rw [q,Parabolic.Graph.point_norm_sq]
  nlinarith [sq_nonneg ‖-slope f w‖]

include h m

theorem height_entry (hw : w ∈ box b) (i j : Fin 2) :
    |hessian f w i j| ≤ 1296 * Z w := by
  have hb := ConnectionTrace.hessian_bound P.spatial_regular hw m.metric m.definite
    (m.bounds _) (m.tilt _ hw) i j
  rw [ConnectionTrace.size,shape_eq P (Local.of_radius h.prepared.toData) hw] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (lower_terms P.cap g k f dt w).1 (by norm_num))

theorem tangent_jet (hw : w ∈ box b) (i j : Fin 2) (r : Fin 3) :
    Jet i w (fun z => graphVector f z j r) 2 (1296 * Z w) := by
  have hT := (P.spatial_regular.contDiff_tangent hw.1 j).differentiable one_ne_zero w.2
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp w.2 hT.hasFDerivAt
  have he := P.spatial_regular.spatial_tangent hw i j
  rw [spatial,hT.lineDeriv_eq_fderiv,ConnectionTrace.point_vertical_smul] at he
  refine Jet.of_line hd.differentiableAt (hd.hasLineDerivAt (axis i))
    ((PiLp.norm_apply_le _ _).trans (X_le (m.tilt _ hw) _)) ?_
  rw [ContinuousLinearMap.comp_apply,he]
  refine (PiLp.norm_apply_le (hessian f w i j • axis (2 : Fin 3)) r).trans ?_
  rw [norm_smul,Sobolev.norm_axis,mul_one,Real.norm_eq_abs]
  exact height_entry h P m hw _ _

theorem conormal_jet (hw : w ∈ box b) (i : Fin 2) (r : Fin 3) :
    Jet i w (fun z => q (slope f z) r) 2 (1296 * Z w) := by
  refine Fin.lastCases ?_ (fun j => ?_) r
  · have hh : (fun z => q (slope f z) (Fin.last 2)) = fun _ => 1 := by
      funext z
      exact Parabolic.Graph.point_vertical _ _
    rw [hh]
    exact (Jet.const _ _ _).mono (by norm_num)
      (mul_nonneg (by norm_num) (lower_nonneg ..))
  have hh : (fun z => q (slope f z) j.castSucc) = fun z => -spatial j f z := by
    funext z
    exact Parabolic.Graph.point_horizontal _ _ _
  rw [hh]
  have hb : |spatial j f w| ≤ 2 := (PiLp.norm_apply_le (slope f w) j).trans
    ((m.tilt _ hw).trans (by norm_num))
  exact (Jet.neg (F := spatial j f)
    ⟨(P.spatial_regular.contDiff_partial hw.1 j).differentiable one_ne_zero _,hb,
      height_entry h P m hw i j⟩)

include he

theorem normal_jet (hw : w ∈ box b) (i : Fin 2) (j : Fin 3) :
    Jet i w (fun z => N z j) 2 (3852 * Z w) := by
  let L : Ambient →L[ℝ] ℝ := EuclideanSpace.proj j
  have hd := (h.smooth_normal.contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have hc := L.hasFDerivAt.comp p hd.hasFDerivAt
  have hu : |(L ∘ NN) p| ≤ 2 :=
    (PiLp.norm_apply_le (NN p) j).trans (PrefixTilt.normal_norm h m hw)
  have hb (l : Fin 3) : |fderiv ℝ (L ∘ NN) p (axis l)| ≤ 642 * Z w := by
    rw [hc.fderiv,ContinuousLinearMap.comp_apply]
    refine (PiLp.norm_apply_le _ j).trans ((PrefixTilt.ordinary_normal h m P hw _).trans ?_)
    rw [Sobolev.norm_axis,mul_one]
    obtain ⟨_,hθ,hg,_,ha,_⟩ := lower_terms P.cap g k f dt w
    linarith only [hθ,hg,ha,PrefixTilt.Model.first_le h P he m hw]
  refine ((pull_entry m hw i hc.differentiableAt hu hb).mono le_rfl
    (show 6 * (642 * Z w) ≤ 3852 * Z w by linarith)).congr ?_
  intro y
  exact congrArg (fun v : Ambient => v j) (h.normal_at (show (w.1,y) ∈ box b from ⟨hw.1,trivial⟩))

theorem weight_jet (hw : w ∈ box b) (i : Fin 2) :
    Jet i w (weight g f) 2 (30888 * Z w) := by
  have hh := Jet.sum (Y := fun r z => q (slope f z) r * N z r) fun r =>
    (conormal_jet h P m hw i r).mul (normal_jet h P he m hw i r)
  have ht := hh.congr (G := weight g f) fun y => (weight_identity g f (w.1,y) (m.definite _)).symm
  refine ⟨ht.diff,?_,ht.bound.trans_eq (by push_cast; ring)⟩
  rw [abs_of_pos (show 0 < weight g f w from Parabolic.Graph.W_pos (m.definite _) _)]
  exact m.W_bound _ hw

end Curvature.Initial.TrialCurvature
