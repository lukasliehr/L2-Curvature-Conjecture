import Curvature.Optical.Bootstrap.Joint.Path.Basic

/-!
# Comparing bulk and continuous path norms

In step 4 of `st:fd112-2:mass` the slab has duration at most one.
The literal supremum of each block is the essential supremum because
the continuous path is specified on the whole closed interval.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time)
open Sobolev (L2Class)
open Heat.Parameter (Time)
open Planar.Bands (realFourier)
open Massive.EnergyProduct (restrict)
open Fourier.ProductL2 (slice slice_of_ae)
open Resolvent (mixed)

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E] {u : PlaneEvent → E}

theorem continuous_slice (h : ClassicalPath (s := s) u) :
    ContinuousOn (slice volume u) (Icc 0 s) := by
  obtain ⟨v,hv,he⟩ := h
  exact continuousOn_iff_continuous_restrict.mpr (hv.congr fun t => (slice_of_ae (he t).symm).symm)

theorem slice_ae (h : ClassicalPath (s := s) u) {t : ℝ} (ht : t ∈ Icc 0 s) :
    ⇑(slice volume u t) =ᵐ[volume] fun x => u (t,x) := by
  obtain ⟨v,_,he⟩ := h
  rw [slice_of_ae (he ⟨t,ht⟩).symm]
  exact he _

theorem path_of_classical (hu : AEStronglyMeasurable u (slab s))
    (h : ClassicalPath (s := s) u) : Path s u := by
  refine ⟨⟨hu,?_⟩,h⟩
  rw [← Sharp.tx_two hu,Sharp.tx]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_slice h)
  refine (eLpNorm_mono_enorm_ae (g := fun _ => ENNReal.ofReal B) ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [enorm_eq_self,enorm_eq_self,← eLpNorm_congr_ae (slice_ae h ht),← Lp.enorm_def,
      ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB t ht)
  rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,enorm_eq_self]
  finiteness

namespace Path

theorem norm_le (h : Path s u) (hs : s ≤ 1) :
    eLpNorm u 2 (slab s) ≤ ⨆ t : Time s, eLpNorm (fun x => u (t,x)) 2 volume := by
  rw [← Sharp.tx_two h.mem.1,Sharp.tx,Planar.Bands.norm_time]
  exact Blocks.time_le_sup hs (fun t : Time s => eLpNorm (fun x => u (t,x)) 2 volume)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem mixed_le (h : Path s u) (C : Cutoff) (hs : s ∈ Ioc 0 1) :
    mixed C s u ≤ realFourier C ⊤ s u := by
  obtain ⟨v,hv,he⟩ := h.continuous
  have ha : Massive.Admissible .sup (restrict s u) v :=
    ⟨h.mem.1.comp_quasiMeasurePreserving (Planar.Bands.restrict_measure s).quasiMeasurePreserving,
      by simp,fun _ => he⟩
  refine (Blocks.two_le_sup C hs.2 ha).trans_eq ?_
  rw [Massive.Xq_eq C ha]
  exact tsum_congr (Blocks.literal C hs.1 hv he)

end Path
end Curvature.Optical.Bootstrap.Joint
