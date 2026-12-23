import Curvature.LeafInverse.Frame
import Curvature.Measure.Divergence

/-!
# The rotation array of a frame

For `st:fd172-1:coordinate-source` and the later lemmas of Part 17. The array has the entries
`A_{jmi} = g(∇_{e_j} e_i, e_m)`, and its length is the square sum over all ordered entries. The
divergence `c_i` of `e_i` is a trace of `A`. Therefore `|c| ≤ √3 |A|`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafInverse
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]

/-- Fields with smooth representatives are smooth sections of the tangent bundle. -/
theorem smoothField_section {V : ∀ x : M, TangentSpace I x} (hV : SmoothField I V) :
    ContMDiff I (I).tangent ∞ (T% V) := by
  intro p
  have hp := mem_chart_source X p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  refine (Atlas.vectorCoords_regularAt_iff hχ hp (k := ∞) (by simp)).mp ?_
  obtain ⟨Y,U,h⟩ := hV p p (mem_extChartAt_source p)
  have hm : chartAt X p p ∈ U := h.mem
  have ht : chartAt X p p ∈ (chartAt X p).target := (chartAt X p).map_source hp
  refine (h.smooth.contDiffAt (h.isOpen.mem_nhds hm)).congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hm,(chartAt X p).open_target.mem_nhds ht] with y hy hy'
  obtain ⟨x,hx,rfl⟩ := (chartAt X p).surjOn hy'
  rw [Atlas.vectorCoords_apply hχ hx]
  exact (h.eval (z := x) (by rwa [extChartAt_source]) hy).symm

namespace Frame

variable {g : BilinearField I M} (F : Frame g) (hg : IsRiemannian I g)

theorem regular (i : Fin 3) : ContMDiff I (I).tangent ∞ (T% fun x => F.e x i) :=
  smoothField_section (F.smooth i)

theorem regular_one (i : Fin 3) : ContMDiff I (I).tangent 1 (T% fun x => F.e x i) :=
  (F.regular i).of_le (by simp)

/-- The rotation array `g(∇_{e_j} e_i, e_m)`. -/
def rotation (j m i : Fin 3) (x : M) : ℝ :=
  g x (hg.vectorDerivative (fun x => F.e x i) x (F.e x j)) (F.e x m)

/-- The square sum of all ordered entries. -/
def rotationSize (x : M) : ℝ := √(∑ j, ∑ m, ∑ i, F.rotation hg j m i x ^ 2)

/-- The divergence of a frame vector. -/
def trace (i : Fin 3) (x : M) : ℝ := hg.divergence (fun x => F.e x i) x

theorem rotationSize_nonneg (x : M) : 0 ≤ F.rotationSize hg x := Real.sqrt_nonneg _

theorem trace_eq (i : Fin 3) (x : M) : F.trace hg i x = ∑ j, F.rotation hg j j i x := by
  letI := tangent_finite I x
  rw [trace,SmoothMetric.divergence,LinearMap.trace_eq_matrix_trace ℝ (F.e x),Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact ((F.ortho x).coord _ j).symm

theorem trace_le (x : M) : √(∑ i, F.trace hg i x ^ 2) ≤ √3 * F.rotationSize hg x := by
  rw [rotationSize,← Real.sqrt_mul zero_le_three]
  refine Real.sqrt_le_sqrt ?_
  have h (i : Fin 3) : F.trace hg i x ^ 2 ≤ 3 * ∑ j, F.rotation hg j j i x ^ 2 := by
    rw [F.trace_eq]
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (F.rotation hg 0 0 i x - F.rotation hg 1 1 i x),
      sq_nonneg (F.rotation hg 0 0 i x - F.rotation hg 2 2 i x),
      sq_nonneg (F.rotation hg 1 1 i x - F.rotation hg 2 2 i x)]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) zero_le_three
  exact Finset.single_le_sum (f := fun m => ∑ i, F.rotation hg j m i x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem trace_continuous (i : Fin 3) : Continuous (F.trace hg i) :=
  hg.divergence_continuous (F.regular_one i)

end Frame

end Curvature.LeafInverse
