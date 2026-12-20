import Curvature.DivCurl.Extension.Embedding
import Curvature.DivCurl.Components.Slice

/-!
# Local embedding into an open Lorentzian extension

Lemma 135.7 (`st:fm206-1:boundary-geometry`). The transverse-coordinate
map identifies the ambient normal and the three included vectors in one
frame. The open extension need only be vacuum at the original points.
All induced metric, connection, second form and curvature comparisons
use that same map and its actual differential.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Chart Atlas Hypersurface

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {h : MaximalVacuum (E := E) g j T o} {p : M}

local notation "I" => 𝓘(ℝ, E)
local notation "χ" => chartAt E p

namespace Extension

variable (A : h.Extension p)

theorem frame_push (b : Frame h.spatial p) (i : Slot) :
    fderiv ℝ (h.collarMap p) (χ p, 0)
      (Local.frame A.slice (χ p) (b.val.map (Tensor.modelDirection E p).toLinearEquiv) i) =
      chartD J (j p) (j p) (h.adapted b i) := by
  have hp := mem_chart_source E p
  have hj := A.rep.source
  induction i using Fin.cases with
  | zero =>
    rw [adapted_zero, Local.frame_zero]
    simpa only [map_zero, zero_add, one_smul] using! h.collar_deriv hp hj 0 1
  | succ i =>
    rw [adapted_succ, Local.frame_succ]
    simpa only [zero_smul, add_zero] using! h.collar_deriv hp hj (b.val i) 0

theorem ambient_components (b : Frame h.spatial p) :
    Local.ambient A.slice (χ p) (b.val.map (Tensor.modelDirection E p).toLinearEquiv) =
      h.ambientArray b := by
  let e := Local.frame A.slice (χ p) (b.val.map (Tensor.modelDirection E p).toLinearEquiv)
  funext i k l m
  have he := A.pull.curvature_map A.center ![e i, e k, e l, e m]
  let d := fderiv ℝ (h.collarMap p) (χ p, 0)
  change curvatureValue A.slice.g (A.slice.L (χ p)) (e i) (e k) (e l) (e m) =
    curvatureValue A.metric (h.collarMap p (χ p, 0)) (d (e i)) (d (e k)) (d (e l)) (d (e m)) at he
  have hd (a : Slot) : d (e a) = chartD J (j p) (j p) (h.adapted b a) := A.frame_push b a
  rw [h.collar_position (mem_chart_source E p), hd, hd, hd, hd] at he
  have H := h.extension_jets A.rep A.rep.source A.rep.mem 0
    ![h.adapted b i, h.adapted b k, h.adapted b l, h.adapted b m]
  exact he.trans H.symm

theorem ricci_zero (u v : E × ℝ) :
    Chart.ricci A.slice.g (A.slice.L (χ p)) u v = 0 := by
  change Chart.ricci (Collar.pulled (h.collarMap p) A.metric) (χ p, 0) u v = _
  rw [A.pull.ricci_map A.center, h.collar_position (mem_chart_source E p)]
  exact h.extension_ricci A.rep _ _

end Extension

/-- **Lemma 135.7** (`st:fm206-1:boundary-geometry`), local chart for the
component calculation. In particular the second form agrees on an open
neighbourhood and the ambient curvature agrees in all four slots. -/
theorem local_slice (h : MaximalVacuum (E := E) g j T o) {p : M} (b : Frame h.spatial p) :
    ∃ s : Slice E (E × ℝ), chartAt E p p ∈ s.U ∧ s.ε = -1 ∧
      s.h = coefficients (chartAt E p) (inducedField I J j g) ∧
      s.b =ᶠ[𝓝 (chartAt E p p)] coefficients (chartAt E p) h.k ∧
      Local.ambient s (chartAt E p p) (b.val.map (Tensor.modelDirection E p).toLinearEquiv) =
        h.ambientArray b ∧
      ∀ u v, Chart.ricci s.g (s.L (chartAt E p p)) u v = 0 := by
  obtain ⟨A⟩ := h.local_extension p
  exact ⟨A.slice, A.center, rfl, rfl, A.second.eventuallyEq_of_mem
    (A.region_open.mem_nhds A.center), A.ambient_components b, A.ricci_zero⟩

end Curvature.DivCurl.MaximalVacuum
