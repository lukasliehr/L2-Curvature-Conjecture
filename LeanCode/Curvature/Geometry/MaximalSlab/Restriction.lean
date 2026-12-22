import Curvature.Geometry.MaximalSlab.NormalProduct
import Curvature.Introduction.Development.Slabs.Basic

/-!
# Restriction of a maximal slab to a closed window

For `st:strategyoftheproof:setting` and `st:strategyoftheproof:bootstrap`. The cut of a
maximal slab over a smaller compact interval is a maximal slab over that interval, with
the restricted metric, clock and flow and with the same full leaves. The window need not
contain either end of the original interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X)
open Temporal (Leaf inclusion)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o) [T2Space M] {r s : ℝ} (hrs : r < s) (hK : Icc r s ⊆ J.carrier)

include h

theorem restriction :
    let K := Time.Domain.closedInterval hrs
    let C := TimeCut.restrict h.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J) hK
    letI := leafManifold (t := t) (K := K) (J := J) hK
    MaximalSlab (C.metric g) K (restricted t K) r s (C.temporalSpace h.space hK).slab.orientation := by
  let K := Time.Domain.closedInterval hrs
  let C := TimeCut.restrict h.space (K := K) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J) hK
  letI := leafManifold (t := t) (K := K) (J := J) hK
  let B := C.temporalSpace h.space hK
  let c : J := ⟨r,hK ⟨le_rfl,hrs.le⟩⟩
  let P := h.parametrization c
  let Q := C.parametrization h.space P hK
  refine ⟨rfl,C.atlas,B.slab.metric,?_,C.smooth_clock h.clock,B.onto,B.slab.timelike,
    B.slab.negative_gradient_future,?_,?_,?_⟩
  · have hv := C.vacuum h.metric ((h.metric.toSmoothMetric.vacuumOn_univ).mpr h.vacuum)
    exact fun p => hv p (mem_univ _)
  · intro u
    exact ⟨B.slab.smooth u,B.slab.slice_metric u,
      C.leaf_complete h.space hK u (h.level _).complete,
      C.leaf_maximal h.space P hK u (h.level _).maximal,
      C.leaf_lapse h.space hK u (h.level _).normalized⟩
  · intro u U γ hγ
    simpa only [sub_left_inj] using
      C.cauchy h.space P hK (fun v hv => h.cauchy_time v hv) u.property U γ hγ
  · intro p
    obtain ⟨γ,hp,_,hc,hv⟩ := Q.normal_line p
    exact ⟨γ,hp,hc,hv⟩

end Curvature.MaximalSlab
