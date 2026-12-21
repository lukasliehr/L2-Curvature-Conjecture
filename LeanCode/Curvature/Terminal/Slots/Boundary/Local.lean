import Curvature.Terminal.Slots.Boundary.Jet
import Curvature.Terminal.Slots.OrderZero.Frame

/-!
# The local equations at the evaluation point

For init:slots the curvature and normal in the flattened model
use one fixed chart. Ricci vanishing is used at the original point
alone, with no field equation on the other side of a boundary.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots
open Harmonic (X)
open DivCurl
open DivCurl.MaximalVacuum (position normalCoord patch normalD position_apply
  normalCoord_apply mem_patch correction)
open Chart Atlas Hypersurface
open Tensor.WeightedContractions

local notation "I" => 𝓘(ℝ,X)
variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

namespace Plaque

variable {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {h : Plaque g j T} {p q : M}

local notation "χ" => chartAt X p
local notation "hχ" => chart_mem_maximalAtlas («I» := I) (n := ∞) p

namespace Extension
variable (A : h.Extension p)

theorem frame_push (b : Frame h.spatial p) (i : Slot) :
    fderiv ℝ (h.collarMap p) (χ p, 0)
      (Local.frame A.slice (χ p) (b.val.map (Tensor.modelDirection X p).toLinearEquiv) i) =
      chartD J (j p) (j p) (h.adapted b i) := by
  have hp := mem_chart_source X p
  have hj := A.rep.source
  induction i using Fin.cases with
  | zero =>
    rw [adapted_zero, Local.frame_zero]
    simpa only [map_zero, zero_add, one_smul] using! h.collar_deriv hp hj 0 1
  | succ i =>
    rw [adapted_succ, Local.frame_succ]
    simpa only [zero_smul, add_zero] using! h.collar_deriv hp hj (b.val i) 0

theorem ambient_components (b : Frame h.spatial p) :
    Local.ambient A.slice (χ p) (b.val.map (Tensor.modelDirection X p).toLinearEquiv) =
      Slots.ambient h.spatial b h.ambient.toSmoothMetric (T p) (mfderiv I J j p).toLinearMap := by
  let e := Local.frame A.slice (χ p) (b.val.map (Tensor.modelDirection X p).toLinearEquiv)
  funext i k l m
  have he := A.pull.curvature_map A.center ![e i, e k, e l, e m]
  let d := fderiv ℝ (h.collarMap p) (χ p, 0)
  change curvatureValue A.slice.g (A.slice.L (χ p)) (e i) (e k) (e l) (e m) =
    curvatureValue A.metric (h.collarMap p (χ p, 0)) (d (e i)) (d (e k)) (d (e l)) (d (e m)) at he
  have hd (a : Slot) : d (e a) = chartD J (j p) (j p) (h.adapted b a) := A.frame_push b a
  rw [h.collar_position (mem_chart_source X p),hd,hd,hd,hd] at he
  have H := h.ambient.jet_on h.atlas A.rep 0 A.rep.source A.rep.mem
    ![h.adapted b i,h.adapted b k,h.adapted b l,h.adapted b m]
  have H' := he.trans H.symm
  simp only [adapted_apply] at H'
  exact H'

theorem ricci_zero (hv : ∀ u v, h.ambient.ricciValue (j p) u v = 0) (u v : X × ℝ) :
    Chart.ricci A.slice.g (A.slice.L (χ p)) u v = 0 := by
  change Chart.ricci (Collar.pulled (h.collarMap p) A.metric) (χ p,0) u v = _
  rw [A.pull.ricci_map A.center,h.collar_position (mem_chart_source X p)]
  have he (a b : F) : Chart.ricci A.metric (extChartAt J (j p) (j p)) a b = 0 := by
    obtain ⟨a,rfl⟩ := (chartD_invertible J A.rep.source).surjective a
    obtain ⟨b,rfl⟩ := (chartD_invertible J A.rep.source).surjective b
    rw [← h.ambient.ricciValue_on h.atlas A.rep A.rep.source A.rep.mem,hv]
  exact he _ _

end Extension

theorem local_slice (h : Plaque g j T) {p : M} (b : Frame h.spatial p)
    (hv : ∀ u v, h.ambient.ricciValue (j p) u v = 0) :
    ∃ s : Slice X (X × ℝ), chartAt X p p ∈ s.U ∧ s.ε = -1 ∧
      s.h = coefficients (chartAt X p) (inducedField I J j g) ∧
      s.b =ᶠ[𝓝 (chartAt X p p)] coefficients (chartAt X p) h.k ∧
      Local.ambient s (chartAt X p p) (b.val.map (Tensor.modelDirection X p).toLinearEquiv) =
        Slots.ambient h.spatial b h.ambient.toSmoothMetric (T p) (mfderiv I J j p).toLinearMap ∧
      ∀ u v, Chart.ricci s.g (s.L (chartAt X p p)) u v = 0 := by
  obtain ⟨A⟩ := h.local_extension p
  exact ⟨A.slice,A.center,rfl,rfl,A.second.eventuallyEq_of_mem
    (A.region_open.mem_nhds A.center),A.ambient_components b,A.ricci_zero hv⟩

end Plaque
end Curvature.Terminal.Slots
