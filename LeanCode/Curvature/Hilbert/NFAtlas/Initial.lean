import Curvature.Hilbert.NFAtlas.Fields
import Curvature.Hilbert.NFAtlas.Scale
import Curvature.ClassicalLapse.SmoothArrays

/-!
# Initial coordinate derivatives

The input Sobolev norm is that of the first derivative array.
Projecting one ordered derivative slot and one metric entry bounds
both the pointwise value and the L² norm of every positive-order
partial needed in the time estimate.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X} (a b : Fin 3)

include ht in
theorem form_smooth : ContDiffOn ℝ ∞ (A.form (F.g t) i) (Ω i) :=
  (contDiffOn_piLp 2).mpr fun j =>
    (metric_smooth F t ht i j.1 j.2).mono (A.subset i)

include ht in
theorem first_smooth : ContDiffOn ℝ ∞ (A.first (F.g t) i) (Ω i) :=
  (contDiffOn_piLp 2).mpr fun j =>
    part_regular (Ω i).isOpen (form_smooth F t ht i) j

include ht in
theorem projected (α : Index) (l : Fin 3) (hx : x ∈ Ω i) :
    classicalPartial (α+unitIndex l) (metricEntry F i a b t) x =
      classicalPartial α (A.first (F.g t) i) x l (a,b) := by
  let L : MatArray →L[ℝ] ℝ := EuclideanSpace.proj (a,b)
  let P : Sobolev.Gradient 3 MatArray →L[ℝ] MatArray := PiLp.proj 2 _ l
  have hh (y) (hy : y ∈ Ω i) :
      part l (metricEntry F i a b t) y = L (P (A.first (F.g t) i y)) := by
    have hd := ((form_smooth F t ht i).contDiffAt ((Ω i).isOpen.mem_nhds hy)).differentiableAt
      (by simp)
    exact DFunLike.congr_fun (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv (axis l)
  have he : EqOn (part l (metricEntry F i a b t))
      (fun y => (L.comp P) (A.first (F.g t) i y)) (Ω i) := fun y hy => hh y hy
  rw [← inner_part (Ω i).isOpen ((metric_smooth F t ht i a b).mono (A.subset i)) α l hx,
    partial_congr (Ω i).isOpen he α hx,partial_post (Ω i).isOpen (first_smooth F t ht i) _ α hx]
  rfl

theorem initial_size (h : F.Limited q W) :
    Wnorm (Ω i) (q+2) 2 (A.first (F.g 0) i) ≤ ENNReal.ofReal W :=
  (Finset.single_le_sum_of_canonicallyOrdered (f := fun j =>
    Wnorm (Ω j) (q+2) 2 (A.first (F.g 0) j)) (Finset.mem_univ i)).trans
      ((ENNReal.ofReal_toReal (F.initial_g (q+2)).finite.ne).symm.trans_le
        (ENNReal.ofReal_le_ofReal h.initial))

theorem projected_le (α : Index) (l : Fin 3) (hx : x ∈ Ω i) :
    |classicalPartial (α+unitIndex l) (metricEntry F i a b 0) x| ≤
      ‖classicalPartial α (A.first (F.g 0) i) x‖ := by
  rw [projected F 0 F.base_mem i a b α l hx,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _)

theorem initial_point (h : F.Limited q W) {α : Index} (hα : degree α ≤ q+1)
    (hx : x ∈ Ω i) : |classicalPartial α (metricEntry F i a b 0) x| ≤
      baseCost W + arrayConstant * W := by
  have hw := zero_le_one.trans h.one
  have hc := zero_le_one.trans one_le_arrayConstant
  by_cases ha : α = 0
  · rw [ha,partial_zero]
    exact (matrix_bounds F 0 F.base_mem i h (A.subset i hx) a b).1.trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨β,j,rfl⟩ := split_index ha
  rw [Weighted.degree_step] at hα
  refine (projected_le F i a b β j hx).trans ?_
  have hb := smooth_arrays i (first_smooth F 0 F.base_mem i) (F.initial_g (q+2) i)
    (Nat.le_of_succ_le_succ hα) hx
  exact hb.trans ((mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hw
    (initial_size F i h)) hc).trans (le_add_of_nonneg_left (zero_le_one.trans (base_one W))))

private theorem derivative_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Region) (m : ℕ) (u : X → E) (α : JetIndex m) :
    eLpNorm (Weighted.derivative D α.val u) 2 (vol D) ≤ Wnorm D m 2 u :=
  Finset.single_le_sum_of_canonicallyOrdered (f := fun β : JetIndex m =>
    eLpNorm (Weighted.derivative D β.val u) 2 (vol D)) (Finset.mem_univ α)

theorem initial_two (h : F.Limited q W) {α : Index} (hα : degree α ≤ q) (l : Fin 3) :
    eLpNorm (classicalPartial (α+unitIndex l) (metricEntry F i a b 0)) 2 (vol (Ω i)) ≤
      ENNReal.ofReal W := by
  have hm : eLpNorm (Weighted.derivative (Ω i) α (A.first (F.g 0) i)) 2 (vol (Ω i)) ≤
      Wnorm (Ω i) (q+2) 2 (A.first (F.g 0) i) :=
    derivative_le (Ω i) (q+2) (A.first (F.g 0) i) ⟨α,Weighted.mem_indices.mpr (by omega)⟩
  rw [eLpNorm_congr_ae (WaveAtlas.Spatial.derivative_formula (first_smooth F 0 F.base_mem i) α)] at hm
  refine (eLpNorm_mono_ae ?_).trans (hm.trans (initial_size F i h))
  filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx
  exact projected_le F i a b α l hx

end NFAtlas
end Curvature.ClassicalLapse
