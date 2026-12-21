import Curvature.Sharp.Single.Multiplier

/-!
# Local square integrability from the mixed norm

Only the essential bound in space is used, before requiring any
weak derivative. Exhaustion by integer balls gives one exceptional
set of times for every compact spatial subset.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp

open Fourier.ProductL2 (slice_square)

variable {E : Type*} [NormedAddCommGroup E] {T : ℝ} {v : ℝ × X → E}

theorem ray_le (T : ℝ) (v : ℝ × X → E) :
    ∀ᵐ x ∂volume, eLpNorm (fun t => v (t,x)) 2 (time T) ≤ Q T v := by
  unfold Q xt
  rw [eLpNorm_exponent_top]
  filter_upwards [enorm_ae_le_eLpNormEssSup
    (fun x => eLpNorm (fun t => v (t,x)) 2 (time T)) volume] with x hx
  rwa [enorm_eq_self] at hx

theorem finite_spatial_square (hv : AEStronglyMeasurable v (slab T)) (K : Set X) :
    eLpNorm v 2 ((time T).prod (volume.restrict K)) ^ 2 ≤ Q T v ^ 2 * volume K := by
  have hm := hv.mono_measure (Measure.prod_mono (le_refl (time T))
    (Measure.restrict_le_self (μ := (volume : Measure X)) (s := K)))
  rw [slice_square,lintegral_prod_symm _ (hm.enorm.pow_const (2:ℕ)),← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (s := K) (ray_le T v)] with x hx
  rw [← slice_square]
  exact ENNReal.pow_le_pow_left hx

theorem finite_spatial (hv : AEStronglyMeasurable v (slab T)) (h : Q T v < ⊤)
    {K : Set X} (hk : volume K < ⊤) :
    MemLp v 2 ((time T).prod (volume.restrict K)) := by
  have hm := hv.mono_measure (Measure.prod_mono (le_refl (time T))
    (Measure.restrict_le_self (μ := (volume : Measure X)) (s := K)))
  exact ⟨hm,(ENNReal.pow_lt_top_iff.mp
    ((finite_spatial_square hv K).trans_lt (ENNReal.mul_lt_top (by finiteness) hk))).resolve_right (by decide)⟩

theorem memLp_slices {ν : Measure X} [SFinite ν] (hv : MemLp v 2 ((time T).prod ν)) :
    ∀ᵐ t ∂time T, MemLp (fun x => v (t,x)) 2 ν := by
  have he := hv.1.ae_eq_mk
  filter_upwards [Fourier.ProductL2.slice_mem hv.1.stronglyMeasurable_mk (hv.ae_eq he),
    Measure.ae_ae_of_ae_prod he] with t ht ht'
  exact ht.ae_eq (Filter.EventuallyEq.symm ht')

theorem local_slices (hv : AEStronglyMeasurable v (slab T)) (h : Q T v < ⊤) :
    ∀ᵐ t ∂time T, ∀ K : Set X, IsCompact K →
      MemLp (fun x => v (t,x)) 2 (volume.restrict K) := by
  have he (n : ℕ) := memLp_slices (finite_spatial hv h
    ((isCompact_closedBall (0:X) (n:ℝ)).measure_lt_top))
  filter_upwards [ae_all_iff.mpr he] with t ht
  intro K hk
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:X)
  obtain ⟨n,hn⟩ := exists_nat_gt R
  exact (ht n).mono_measure (Measure.restrict_mono_set _
    (hR.trans (closedBall_subset_closedBall hn.le)))

theorem locallyIntegrable_slices (hv : AEStronglyMeasurable v (slab T)) (h : Q T v < ⊤) :
    ∀ᵐ t ∂time T, LocallyIntegrable (fun x => v (t,x)) volume := by
  filter_upwards [local_slices hv h] with t ht
  refine locallyIntegrable_iff.mpr fun K hk => ?_
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  exact (ht K hk).integrable (by norm_num)

end Curvature.Sharp
