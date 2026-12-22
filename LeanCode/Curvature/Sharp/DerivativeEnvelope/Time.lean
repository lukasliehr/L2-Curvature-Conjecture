import Curvature.Sharp.EnergyEnvelope
import Curvature.Sharp.ProductEnvelope
import Curvature.Sharp.IntegratedProduct

/-!
# Bilinear integration by parts on the closed interval

For `sc:sharp:derivative-envelope` use the vector-valued time
product rule on pairs. Its first argument contributes the first
path and its second argument contributes the second path.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.DerivativeEnvelope
open Sobolev (L2Class)
open ProductEnvelope (Plane multiply multiply_comm)
open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (length interval_integrable)

variable {T t : ℝ} (C : Cutoff) (k l m : ℕ)

def output : L1Class ℂ →L[ℂ] Plane := block C k ∘L l1 ℂ

def B : Plane →L[ℂ] Plane →L[ℂ] Plane :=
  (ContinuousLinearMap.compL ℂ Plane (L1Class ℂ) Plane (output C k)).comp
    (multiply.bilinearComp (project C l) (project C m))

theorem B_apply (x y : Plane) :
    B C k l m x y = output C k (multiply (project C l x) (project C m y)) := rfl

theorem B_swap (x y : Plane) : B C k l m x y = B C k m l y x := by
  rw [B_apply,B_apply,multiply_comm]

variable (u w : Energy T ℂ)

def P (t : ℝ) : Plane :=
  ∫ s in (0:ℝ)..t, B C k l m (slice volume u.dt s) (w.value s)

theorem integrable :
    Integrable (fun s => B C k l m (slice volume u.dt s) (w.value s)) (time T) :=
  memLp_one_iff_integrable.mp ((B C k l m).memLp_of_bilin 1 u.dt_slice_mem w.value_mem)

theorem continuous : ContinuousOn (P C k l m u w) (Icc 0 T) := by
  have h := integrable C k l m u w
  rw [time_open] at h
  exact Fourier.TimeSlices.primitive_continuous u.pos.le h

def path : Path T :=
  ⟨fun t => P C k l m u w t.val, (continuous C k l m u w).restrict⟩

private def mixed : (Plane × Plane) →L[ℝ] (Plane × Plane) →L[ℝ] Plane :=
  ((B C k l m).bilinearRestrictScalars ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ Plane Plane) (ContinuousLinearMap.snd ℝ Plane Plane)

set_option maxHeartbeats 550000 in
theorem integration_by_parts (ht : t ∈ Icc 0 T) :
    P C k l m u w t + P C k m l w u t =
      B C k l m (u.value t) (w.value t) - B C k l m (u.value 0) (w.value 0) := by
  let f (s : ℝ) := (u.value s,w.value s)
  let g (s : ℝ) := (slice volume u.dt s,slice volume w.dt s)
  have hc : ContinuousOn f (Icc 0 T) := u.value_continuous.prodMk w.value_continuous
  have hi : Integrable g (length 0 T) := by
    rw [← time_open]
    exact (u.dt_slice_mem.integrable (by norm_num)).prodMk
      (w.dt_slice_mem.integrable (by norm_num))
  have hs : length 0 t ≤ length 0 T := Measure.restrict_mono_set _ (Ioo_subset_Ioo_right ht.2)
  have hp (s : ℝ) (h : s ∈ Icc 0 T) : f s = f 0 + ∫ r in (0:ℝ)..s, g r := by
    have hh := interval_integrable hi (left_mem_Icc.mpr u.pos.le) h
    apply sub_eq_iff_eq_add'.mp
    apply Prod.ext
    · change u.value s - u.value 0 =
        ContinuousLinearMap.fst ℝ Plane Plane (∫ r in (0:ℝ)..s, g r)
      rw [← (ContinuousLinearMap.fst ℝ Plane Plane).intervalIntegral_comp_comm hh]
      exact u.value_increment 0 (left_mem_Icc.mpr u.pos.le) s h
    · change w.value s - w.value 0 =
        ContinuousLinearMap.snd ℝ Plane Plane (∫ r in (0:ℝ)..s, g r)
      rw [← (ContinuousLinearMap.snd ℝ Plane Plane).intervalIntegral_comp_comm hh]
      exact w.value_increment 0 (left_mem_Icc.mpr w.pos.le) s h
  have h := Heat.time_product (mixed C k l m) ht.1 (hi.mono_measure hs)
    (hc.mono (Icc_subset_Icc_right ht.2)) (fun s hs => hp s (Icc_subset_Icc_right ht.2 hs))
  have he : (fun s => mixed C k l m (f s) (g s)) =
      (fun s => B C k m l (slice volume w.dt s) (u.value s)) :=
    funext fun _ => B_swap C k l m _ _
  rw [he] at h
  exact h.symm

end Curvature.Sharp.DerivativeEnvelope
