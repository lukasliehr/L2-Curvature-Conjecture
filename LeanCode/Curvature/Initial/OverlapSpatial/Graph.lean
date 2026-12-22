import Curvature.Initial.OverlapSpatial.Test
import Curvature.Initial.OverlapCoefficients.Basic

/-!
# Graph equation for the selected height remainder

All differentiations take place on the open strip, which contains
the entire closed cylinder of the shell estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.OverlapSpatial
open Parabolic.Interior (Event Q D Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open Parabolic.Graph (Field Ambient Label Plane)
open SpatialRemainders (Graph Coef Source MatrixCoef matrixLength entry length flag
  direction Y B P der Index)
open OverlapCylinder (ℓ ell_pos)
open Sobolev (directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {M K L η r R : ℝ} {Λ : ℕ → ℝ} {m n : ℕ}

open Continuity (times box)
open Parabolic.Graph (slope hessian strip)
open Parabolic.Continuation (remainder)
open OverlapCoefficients (A F)
open Sobolev (axis)

variable {f v : Label → ℝ} (h : OverlapCylinder.Result f v M η)

def graph : Graph where
  r := remainder f
  Ω := strip (Ioo (-2:ℝ) 2)
  O := univ
  opened := isOpen_Ioo.prod isOpen_univ
  target := isOpen_univ
  smooth := (h.graph.smooth.mono (show strip (Ioo (-2:ℝ) 2) ⊆ box h.graph.cap from
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl).trans
      (Continuity.box_mono h.graph.le_cap))).sub contDiffOn_fst
  into := fun _ _ => trivial

include h in
theorem hessian_eq {z : Event} (hz : z ∈ box 2) (i j : Fin 2) :
    D (D (remainder f)) z i j = hessian (remainder f) z i j := by
  rw [Parabolic.Continuation.hessian_remainder,Parabolic.Interior.D_apply]
  have he : (fun y => D (remainder f) (z.1,y)) = fun y => slope f (z.1,y) :=
    funext fun y => h.D_eq (show (z.1,y) ∈ box 2 from ⟨hz.1,trivial⟩)
  rw [he]
  have hc := h.graph.spatial_regular
  have hh := (hc.contDiff_slope hz.1).differentiable one_ne_zero z.2
  have hp := DFunLike.congr_fun
    (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z.2 hh.hasFDerivAt).fderiv) (axis i)
  exact hp.symm.trans (((hc.contDiff_partial hz.1 j).differentiable one_ne_zero z.2).lineDeriv_eq_fderiv.symm)

include h in
theorem time_eq {z : Event} (hz : z ∈ strip (Ioo (-2:ℝ) 2)) :
    Parabolic.Interior.dt (remainder f) z = v z - 1 := by
  have hi : strip (Ioo (-2:ℝ) 2) ⊆ box h.graph.cap :=
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl).trans (Continuity.box_mono h.graph.le_cap)
  have hn : box h.graph.cap ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) hi
  have hh := (h.graph.smooth.contDiffAt hn).differentiableAt (by simp)
  change fderiv ℝ (fun x : Event => f x - x.1) z (1,0) = _
  rw [h.graph.dt_eq (hi hz),fderivWithin_of_mem_nhds hn,
    fderiv_fun_sub hh differentiableAt_fst,sub_apply,fderiv_fst]
  rfl

theorem equation {g k : Field} {S : WithTop ℝ} (u : Continuity.Incoming g k S)
    (hu : ((2:ℝ) : WithTop ℝ) < S) (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (hp : ∀ x, (g x).PosDef) (hs : ∀ x, (k x).IsSymm)
    (H : OverlapCylinder.Result u.solution.f u.solution.dt M η) :
    (graph H).Equation (A g) (F g k) := by
  refine ⟨(OverlapCoefficients.smooth_A g hg hp).contDiffOn,
    (OverlapCoefficients.smooth_F g k hg hk hp hs).contDiffOn,?_⟩
  intro z hz
  have hz' : z ∈ strip (Ioo (-2:ℝ) 2) := hz
  have hb : z ∈ box 2 := ⟨Ioo_subset_Icc_self hz'.1,trivial⟩
  have hv : z.1 ∈ Parabolic.Continuation.domain (-2) S :=
    ⟨hb.1.1,(WithTop.coe_le_coe.mpr hb.1.2).trans_lt hu⟩
  change Parabolic.Interior.dt (remainder u.solution.f) z = _
  rw [time_eq H hz',u.solution.equation (show z ∈ strip (Parabolic.Continuation.domain (-2) S) from ⟨hv,trivial⟩),← Parabolic.Continuation.remainder_rhs]
  simp only [Graph.matrix,Graph.eval,Graph.graph,graph,Function.comp_apply,
    hessian_eq H hb,H.D_eq hb,Parabolic.Continuation.remainderRhs,Parabolic.Continuation.slope_remainder]
  rfl

end Curvature.Initial.OverlapSpatial
