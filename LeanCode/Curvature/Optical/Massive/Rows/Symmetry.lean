import Curvature.Optical.Massive.Rows.Column
import Curvature.Optical.Massive.Blocks.Parts
import Curvature.Optical.Hodge.Operators.Core
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Symmetry on the compact smooth domain

For `st:fd110-1:rows`, divergence on a differentiated section
contracts precisely its two covector slots. The parallel column
therefore gives the formal adjoint identity. Density also gives
closability, without a global comparison hypothesis.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Block

open Sharp (X)
open Sobolev (Gradient)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] (D : Block W) (P : Plane)

theorem negTrace_eq {Z : X → Gradient 2 W} (hZ : ContDiff ℝ ∞ Z) (x : X) :
    D.negTrace P Z x = -∑ i, D.extra.grad P Z x i i := by
  simp only [negTrace,P.field_divergence,D.extra_grad P (hZ.differentiable (by simp) x),
    Finset.sum_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => P.omega x (P.e x j) j i • Z x i)]
  congr 2
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [P.omega_skew,neg_smul]; rfl

namespace Clifford

variable {D} (h : D.Clifford)
include h

theorem column_trace {v : X → W} (hv : ContDiff ℝ ∞ v) (x : X) :
    D.negTrace P (fun y => D.column (v y)) x = -D.expr P v x := by
  rw [D.negTrace_eq P (show ContDiff ℝ ∞ (fun y => D.column (v y)) from
    (D.column.restrictScalars ℝ).contDiff.comp hv),expr,D.expand]
  simp only [h.column_gradient P (hv.differentiable (by simp) x),column_apply]

theorem symmetric {u v : X → W} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) :
    (∫ x, ⟪D.expr P v x,u x⟫_ℂ ∂P.area) = ∫ x, ⟪v x,D.expr P u x⟫_ℂ ∂P.area := by
  have he := parts h.metric P hu
    (show ContDiff ℝ ∞ (fun x => D.column (v x)) from
      (D.column.restrictScalars ℝ).contDiff.comp hv)
    (hk.comp_left (map_zero D.column))
  simp only [h.column_pair,h.column_trace P hv,inner_neg_left,integral_neg,neg_inj] at he
  exact he.symm

theorem core_formalAdjoint : (D.core P).IsFormalAdjoint (D.core P) := by
  intro z w
  obtain ⟨v,hv,hk,hz,hz'⟩ := (D.mem_graph_core P).mp ((D.core P).mem_graph z)
  obtain ⟨u,hu,_,hw,hw'⟩ := (D.mem_graph_core P).mp ((D.core P).mem_graph w)
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((h.symmetric P hu hv hk).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hz',hw] with x hx hy using congrArg₂ (inner ℂ) hx hy
  · apply integral_congr_ae
    filter_upwards [hz,hw'] with x hx hy using congrArg₂ (inner ℂ) hx.symm hy.symm

theorem closable [CompleteSpace W] : (D.core P).IsClosable :=
  (LinearPMap.adjoint_isClosed (D.dense_core P)).isClosable.leIsClosable
    ((h.core_formalAdjoint P).le_adjoint (D.dense_core P))

end Clifford
end Curvature.Optical.Massive.Block
