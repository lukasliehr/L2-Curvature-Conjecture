import Curvature.Graph.SmoothMap.Overlap.Normal

/-!
# Invariance of the trace of the graph jet

For `st:fd030-3:smooth-map`, trace the graph expression first
in the fixed frame, then in its image under the label transition.
Its second derivative is retained in both transformation laws.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.SmoothMap

open Sobolev (axis)
open NormalFoliation (time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)

open Jacobi


namespace Overlap

variable {F F' : Param → Chart.Form Param} {W U D : Set Param} {f : Param → Param}
    {z : Param} {p q : Slope} {Q R : Hess}

theorem induced_metric (hF : Chart.IsMetricOn F U) (hz : z ∈ U)
    (hp : (Chart.gram (inducedForm F z p) b₀).PosDef) :
    Chart.IsMetricOn (fun _ => inducedForm F z p) univ := by
  refine ⟨isOpen_univ,contDiffOn_const,fun _ _ _ _ => hF.symm _ hz _ _,fun _ _ => ?_⟩
  apply Chart.Form.invertible_of_injective
  intro u v huv
  by_contra hn
  have hh : (b₀).equivFun (u-v) ≠ 0 :=
    (map_ne_zero_iff _ (b₀).equivFun.injective).mpr (sub_ne_zero.mpr hn)
  have he := hp.dotProduct_mulVec_pos hh
  rw [star_trivial,Chart.gram,LinearMap.BilinForm.dotProduct_toMatrix_mulVec,
    LinearEquiv.symm_apply_apply,ContinuousLinearMap.toBilinForm_apply,
    map_sub (inducedForm F z p),huv,sub_self,zero_apply] at he
  exact lt_irrefl _ he

theorem contraction_invariant (P : Chart.MetricPullbackOn f F F' W U D) (hz : z ∈ W)
    (hq : (Chart.gram (inducedForm F' (f z) q) b₀).PosDef)
    (L : X ≃L[ℝ] X) (hl : ∀ u, fderiv ℝ f z (lift p u) = lift q (L u))
    (he : ∀ u, row p u = row q (fderiv ℝ f z u))
    (hh : ∀ u v, Q u v + row q (fderiv ℝ (fderiv ℝ f) z (lift p u) (lift p v)) = R (L u) (L v)) :
    contraction F z p Q = contraction F' (f z) q R := by
  have h₂ := induced_metric P.target (P.mapsTo hz) hq
  let e := (b₀).map L.toLinearEquiv
  have hd (i : Fin 3) : e i = L (axis i) := by
    unfold e
    rw [Basis.map_apply,basis_axis]
    rfl
  have hg : Chart.gram (inducedForm F z p) b₀ = Chart.gram (inducedForm F' (f z) q) e := by
    ext i j
    rw [Chart.gram_apply,Chart.gram_apply,hd,hd,basis_axis,basis_axis]
    change F z (lift p (axis i)) (lift p (axis j)) = _
    rw [P.metric z hz,hl,hl]
    rfl
  have ht := (h₂.metricTrace_eq_sum (mem_univ (0 : X)) e (fun _ => secondIn F' (f z) q R)).symm.trans
    (h₂.metricTrace_eq_sum (mem_univ (0 : X)) b₀ (fun _ => secondIn F' (f z) q R))
  simp only [basis_axis,hd] at ht
  rw [contraction,contraction,hg,← ht]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [secondIn_apply,secondIn_apply,he,P.christoffel_map hz,hl,hl,map_add,← add_assoc,hh]

end Overlap
end Curvature.Graph.SmoothMap
