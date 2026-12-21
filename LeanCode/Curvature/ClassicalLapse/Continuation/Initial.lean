import Curvature.ClassicalLapse.InitialCharts.Basic
import Curvature.Hilbert.CoordinateBounds
import Curvature.Green.Comparison.Norm
import Curvature.Green.Capacity.Chain.Constants

/-!
# Initial kinetic size in the fixed atlas

The coordinate estimate costs one power of the comparison constant
for the two covariant slots and three quarters of a power for volume.
The initial choices depend only on the data and the prescribed end.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure metricMatrix)
open Extension.Classical (Wnorm entries)
open Weighted (vol)
open Tensor (ofFormField)
local notation "I" => 𝓘(ℝ,X)

def m₀ (D : MaximalData) := (D.metric.tensorL2 (ofFormField D.k)).toReal
theorem m₀_nonneg (D : MaximalData) : 0 ≤ m₀ D := ENNReal.toReal_nonneg

namespace InitialCharts
variable {D : MaximalData} {P : EndData D} (C : InitialCharts P)

theorem second_length (i : Fin (C.N+1)) {x : X} (hx : x ∈ (C.A.chart i).target) :
    ‖Hilbert.chartComponents (C.A.chart i) (ofFormField D.k) x‖ =
      ‖C.A.form D.k i x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Bochner.sum_rank_two,Extension.Classical.matrix_length_sq,
    Atlas.form,entries.apply_symm_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  change (Tensor.inChart Initial.basis (C.A.chart i) (ofFormField D.k) Fin.elim0 ![j,l] x)^2 = _
  rw [Tensor.inChart_ofFormField _ (C.A.atlas i) _ _ _ hx]
  simp [metricMatrix,Initial.basis,Sobolev.axis]

theorem smaller_kinetic (i : Fin (C.N+1)) :
    eLpNorm (fun x => D.metric.tensorNorm (ofFormField D.k x)) 2
      ((volumeMeasure D.metric).restrict (C.A.smaller i)) ≤
      ENNReal.ofReal (C.c ^ (7/4:ℝ)) * Wnorm (Ω i) 0 2 (C.A.form D.k i) := by
  let f := fun x => D.metric.tensorNorm (ofFormField D.k x)
  have hc := zero_lt_one.trans_le C.one
  have hh := (((C.comparison i).mono (show C.A.smaller i ⊆ (C.A.chart i).source from
    inter_subset_left)).scalar D.metric (C.A.atlas i)
      (C.A.smaller_open i).measurableSet.nullMeasurableSet f 2).1
  rw [C.A.image i,ENNReal.toReal_ofNat,show (2:ℝ)*2 = 4 by norm_num] at hh
  have he : ∀ᵐ y ∂vol (Ω i), ‖(f ∘ (C.A.chart i).symm) y‖ ≤ C.c * ‖C.A.form D.k i y‖ := by
    filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with y hy
    have h := (Hilbert.CoordinateBounds.tensor D.metric (C.A.atlas i)
      (C.comparison i) (C.A.subset i hy) (ofFormField D.k)).2
    rw [C.second_length i (C.A.subset i hy)] at h
    norm_num at h
    rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ f _ from Real.sqrt_nonneg _)]
    exact h
  have hk : eLpNorm (C.A.form D.k i) 2 (vol (Ω i)) ≤ Wnorm (Ω i) 0 2 (C.A.form D.k i) := by
    have he := Finset.single_le_sum (f := fun β : Weighted.JetIndex 0 =>
      eLpNorm (Weighted.derivative (Ω i) β.val (C.A.form D.k i)) 2 (vol (Ω i)))
      (fun _ _ => zero_le) (Finset.mem_univ (Weighted.zeroIndex 0))
    rw [show (Weighted.zeroIndex 0).val = 0 from rfl,Weighted.derivative_zero] at he
    exact he
  refine hh.trans ((mul_le_mul_right ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans
    (mul_le_mul_right hk _)) _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
    ← Real.rpow_add_one hc.ne',show (3/4:ℝ)+1 = 7/4 by norm_num]

include C in
theorem initial_bound :
    D.metric.tensorL2 (ofFormField D.k) ≤
      ENNReal.ofReal (C.c ^ (7/4:ℝ)) * hSize 0 (C.A.form D.k) := by
  have hcov : (⋃ i, C.A.smaller i) = univ :=
    iUnion_eq_univ_iff.mpr fun x => by
      obtain ⟨i,hi,hy⟩ := C.A.cover x
      exact ⟨i,hi,hy⟩
  have he := Green.Capacity.finite_union_two (volumeMeasure D.metric) C.A.smaller
    (fun p => D.metric.tensorNorm (ofFormField D.k p))
  rw [hcov,Measure.restrict_univ] at he
  rw [hSize,Finset.mul_sum]
  exact he.trans (Finset.sum_le_sum fun i _ => C.smaller_kinetic i)

include C in
theorem initial_finite : D.metric.tensorL2 (ofFormField D.k) < ⊤ :=
  C.initial_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (C.initial_k 0).finite)

theorem m₀_le : m₀ D ≤ C.c ^ (7/4:ℝ) * (hSize 0 (C.A.form D.k)).toReal := by
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (C.initial_k 0).finite).ne C.initial_bound
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (zero_le_one.trans C.one) _)] at hh

end InitialCharts
end Curvature.ClassicalLapse
