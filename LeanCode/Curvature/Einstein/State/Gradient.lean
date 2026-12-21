import Curvature.Einstein.State.Metric
import Curvature.Einstein.State.Frozen.Basic

/-!
# Propagation of the spatial rows of a frozen solution

For `st:fd029-3:linear-step`, a spatial row of the normalized system
differentiates to the spatial derivative of the velocity. Integrate the
row identity with the original orientation from zero. The same spatial
derivatives of the metric primitive are obtained by bounded evaluation
of the integrated Sobolev lifts.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex)
open Reduction (E State decode)

variable {T t : ℝ} {K L : Region} {G : Field E} {V Y : Field State}


theorem Curve.jets_primitive {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {k : ℕ∞} {u : Field W}
    (hu : Curve (Icc (-T) T) k u) (hT : 0 < T) (α : MultiIndex 3) (ht : t ∈ (Icc (-T) T)) :
    jets α (primitive u) t = primitive (jets α u) t := by
  let m := (∑ i, α i) + 2
  have he := (hu.integral hT).unique m ht (hu.integrated m t) (hu.integrated_repr m ht)
  rw [← (hu.integral hT).jetMap_eq α m le_rfl ht,← he]
  exact funext (hu.integrated_jet m α le_rfl ht)

theorem Curve.gradient_primitive {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {k : ℕ∞} {u : Field W}
    (hu : Curve (Icc (-T) T) k u) (hT : 0 < T) (ht : t ∈ (Icc (-T) T)) (x : Domain) (j : Fin 3) :
    fderiv ℝ (primitive u t) x (axis j) = primitive (jets (Mixed.unitIndex j) u) t x := by
  rw [← hu.jets_primitive hT _ ht,jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit]
  rfl

namespace SmoothPath
variable (h : SmoothPath K L T G V) (hy : Curve (Icc (-T) T) ⊤ Y) (he : Solves T G V Y)
    (hi : ∀ x, ∀ j : Fin 3, fderiv ℝ (G 0) x (axis j) = Reduction.row j.succ (Y 0 x))

include h hy he

theorem row_derivative (ht : t ∈ (Icc (-T) T)) (x : Domain) (j : Fin 3) :
    HasDerivWithinAt (fun r => Reduction.row j.succ (Y r x))
      (jets (Mixed.unitIndex j) (velocity Y) t x) (Icc (-T) T) t := by
  have hz : G t x ∈ Reduction.domain := Reduction.region_subset L (h.values t ht x)
  have hd := (Reduction.row j.succ).hasFDerivAt.comp_hasDerivWithinAt t (he t ht x)
  rw [rhs_spatial hz] at hd
  have hY := ((hy.smooth ht).differentiable (by simp) x).hasFDerivAt
  have hf := ((Reduction.row 0).hasFDerivAt.comp x hY).fderiv
  rw [jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit]
  change HasDerivWithinAt _ (fderiv ℝ (Reduction.row 0 ∘ Y t) x (axis j)) _ _
  rw [hf]
  exact hd

theorem row_increment (ht : t ∈ (Icc (-T) T)) (x : Domain) (j : Fin 3) :
    primitive (jets (Mixed.unitIndex j) (velocity Y)) t x =
      Reduction.row j.succ (Y t x) - Reduction.row j.succ (Y 0 x) := by
  have hs : uIcc (0:ℝ) t ⊆ (Icc (-T) T) := uIcc_subset_Icc h.zero_mem ht
  have hv : Curve (Icc (-T) T) ⊤ (velocity Y) := hy.linear (Reduction.row 0)
  have hc : ContinuousOn (fun s => jets (Mixed.unitIndex j) (velocity Y) s x) (Icc (-T) T) := by
    obtain ⟨w,hw,heq⟩ := hv.boundedJets.bounded (Mixed.unitIndex j)
    exact ((BoundedContinuousFunction.evalCLM ℝ x : (Domain →ᵇ E) →L[ℝ] E).continuous.comp_continuousOn
      hw.continuousOn).congr fun s hst => congrFun (heq s hst).symm x
  have hr := ((hy.linear (Reduction.row j.succ)).evaluate x).continuousOn
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (hr.mono hs) _ (hc.mono hs).intervalIntegrable
  intro r hr
  have hri : r ∈ Ioo (-T) T := uIoo_subset_Ioo h.zero_mem ht hr
  exact ((h.row_derivative hy he (Ioo_subset_Icc_self hri) x j).hasDerivAt
    (Icc_mem_nhds hri.1 hri.2)).hasDerivWithinAt

include hi

theorem evolve_gradient :
    ∀ t ∈ (Icc (-T) T), ∀ x, DifferentiableAt ℝ (evolveMetric (G 0) Y t) x ∧
      ∀ j : Fin 3, fderiv ℝ (evolveMetric (G 0) Y t) x (axis j) = Reduction.row j.succ (Y t x) := by
  intro t ht x
  have hv : Curve (Icc (-T) T) ⊤ (velocity Y) := hy.linear (Reduction.row 0)
  have hg := h.initial.differentiable (by simp) x
  have hu := ((hv.integral h.time).smooth ht).differentiable (by simp) x
  refine ⟨hg.add hu,fun j => ?_⟩
  change fderiv ℝ (G 0 + primitive (velocity Y) t) x (axis j) = _
  rw [fderiv_add hg hu,add_apply,hi x j,hv.gradient_primitive h.time ht x j,
    h.row_increment hy he ht x j,add_sub_cancel]

theorem evolve_path (hvalues : ∀ t ∈ (Icc (-T) T), ∀ x, decode (evolveMetric (G 0) Y t x) ∈ L.carrier) :
    SmoothPath K L T (evolveMetric (G 0) Y) Y := by
  have hv : Curve (Icc (-T) T) ⊤ (velocity Y) := hy.linear (Reduction.row 0)
  refine ⟨⟨h.pair,h.time,h.cap,?_,hvalues,hy.of_le le_top,?_,?_,h.evolve_gradient hy he hi⟩,hy⟩
  · exact (h.initial.continuous.comp continuous_snd).continuousOn.add (hv.integral h.time).joint
  · rw [evolveMetric_initial]
    exact h.initial
  · intro t _
    rw [evolveMetric_initial]

end SmoothPath
end Curvature.Einstein.Iteration
