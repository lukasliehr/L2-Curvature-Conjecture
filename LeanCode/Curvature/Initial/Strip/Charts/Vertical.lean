import Curvature.Initial.Strip.Charts.Implicit
import Curvature.Initial.Strip.Charts.Open

/-!
# Vertical derivative in the physical chart

At fixed parameter, transform the last coordinate vector by the
orthogonal frame. The reciprocal speed formula on the open chart
then computes the corresponding joint directional derivative.
-/

open Filter Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Strip.Charts

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip vertical horizontal point)
open Continuity (Incoming region times)
open Continuity.Parameters (Family)
open GraphExtension (U plus Phi_at)
open Sobolev (axis)
local notation "op" => euclideanOperator

variable (F : Family) {p : Site} {s : ℝ} {S : WithTop ℝ} {g k : Field}

theorem root_inverse (hp : p ∈ closed F) :
    inverse F p ∈ times 2 ∧ residual F (p,inverse F p) = 0 := by
  obtain ⟨t,ht,hz⟩ := root F hp
  rw [phase_of_root F hp.1 ((WithTop.coe_le_coe.mpr ht.2).trans_lt (F.last _ hp.1)) hz]
  exact ⟨ht,hz⟩

theorem fixed_derivative (u : Incoming g k S) (hd : Local.Prepared 1 g k)
    (ht : s ∈ times 2) (hS : ((2:ℝ):WithTop ℝ) < S) (v : Plane) :
    let x := Φ (plus u.solution.f) (s,v)
    DifferentiableAt ℝ (phase S u.solution.f) x ∧
    fderiv ℝ (phase S u.solution.f) x (axis 2) = (u.solution.dt (s,v))⁻¹ := by
  obtain ⟨T,hT,hT'⟩ := Local.Maximal.later hS
  have H := open_chart u hd hT hT'
  have hw : (s,v) ∈ strip (Iio T) := ⟨ht.2.trans_lt hT,trivial⟩
  have hh : Φ (plus u.solution.f) (s,v) ∈ below T u.solution.f := by
    rw [← H.range_eq]
    exact ⟨_,hw,rfl⟩
  have hf := (Continuity.Flat.collar u hd
    ((WithTop.coe_lt_coe.mpr (by norm_num : (-1:ℝ) < 2)).trans hS)).height
  refine ⟨(H.smooth.contDiffAt (H.open_set.mem_nhds hh)).differentiableAt (by simp),?_⟩
  exact (H.derivative _ hw).trans (congrArg Inv.inv (GraphExtension.extended_speed u hf hd
    ⟨ht.1,(WithTop.coe_le_coe.mpr ht.2).trans_lt hS⟩ v))

theorem graph_derivative (hp : p ∈ closed F) :
    DifferentiableAt ℝ (phase (F.S p.2) (height F p.2)) (coordinates F p) ∧
    fderiv ℝ (phase (F.S p.2) (height F p.2)) (coordinates F p) (axis 2) =
      ((F.u p.2 hp.1).solution.dt (inverse F p,y F p))⁻¹ := by
  obtain ⟨ht,hz⟩ := root_inverse F hp
  have he := graph_of_root F hz
  rw [height_eq F hp.1] at he ⊢
  exact he ▸ fixed_derivative (F.u _ hp.1) (F.prepared hp.1) ht (F.last _ hp.1) (y F p)

def direction (F : Family) (p : Site) : Site := (op (F.Q p.2) (axis 2),0)

theorem reciprocal (hp : p ∈ closed F) :
    fderiv ℝ (inverse F) p (direction F p) =
      ((F.u p.2 hp.1).solution.dt (inverse F p,y F p))⁻¹ := by
  obtain ⟨hd,he⟩ := graph_derivative F hp
  let L := op (F.Q p.2)ᵀ
  let v := op (F.Q p.2) (axis 2)
  have hc := (joint_inverse_at F hp).differentiableAt (by simp)
  have hi₁ : HasFDerivAt (inverse F) (fderiv ℝ (inverse F) p) (p.1,p.2) := hc.hasFDerivAt
  have hh := DFunLike.congr_fun (hi₁.comp p.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).fderiv v
  have hi := DFunLike.congr_fun (hd.hasFDerivAt.comp p.1 L.hasFDerivAt).fderiv v
  have hx : L v = axis 2 := Continuity.Transport.transpose_left (F.orthogonal _ hp.1) _
  exact ((hh.symm.trans hi).trans (congrArg (fderiv ℝ (phase (F.S p.2) (height F p.2))
    (coordinates F p)) hx)).trans he

theorem positive (hp : p ∈ closed F) :
    0 < fderiv ℝ (inverse F) p (direction F p) :=
  (inv_pos.mpr (speed_pos F hp.1 (root_inverse F hp).1)).trans_eq (reciprocal F hp).symm

end Curvature.Initial.Strip.Charts
