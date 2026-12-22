import Curvature.Optical.Bootstrap.WeakRay.Columns.Mixed
import Curvature.Optical.Bootstrap.Integrated.Increment

/-!
# Reading Euclidean energy on smooth lists

For the column estimate in `st:fd112-2:weak-ray` the bulk
representatives agree with their ordinary derivatives in all three
directions. Continuity into spatial L² identifies the initial class
with the actual value of the smooth field.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay.Columns

open Sharp (X time slab openSlab RealEnergy)
open Sharp.Euclidean (energy energy_finite_iff energy_of_ae realSize_physical)
open Sobolev (Gradient axis HasWeakDeriv hasWeakDeriv_of_contDiffOn Hs)
open Planar (strip)
open SectionCurl.Commutator (D T Z D_smooth)
open Massive.Arrays (Bound)

variable {s : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : PlaneEvent → V} (hs : 0 < s)
    (hF : ContDiffOn ℝ ∞ F (strip s))

local notation "J" => Time.Domain.closedInterval hs

def Direction (v : PlaneEvent) := v = T ∨ ∃ i : Fin 2, v = Z (axis i)

include hF

omit [FiniteDimensional ℝ V] in
theorem weak (v : PlaneEvent) : HasWeakDeriv volume (openSlab s) [v] F (D J v F) := by
  letI : (volume : Measure PlaneEvent).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hsub : (openSlab s : Set _) ⊆ strip s := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hh : ContDiffOn ℝ 1 F (openSlab s) := (hF.mono hsub).of_le (by simp)
  refine HasWeakDeriv.congr (hasWeakDeriv_of_contDiffOn hh v) EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (openSlab s).isOpen.measurableSet] with z hz
  change _ = fderivWithin ℝ F (strip s) z v
  rw [fderivWithin_of_mem_nhds (mem_of_superset ((openSlab s).isOpen.mem_nhds hz) hsub)]

private theorem initial {u : RealEnergy s V} (hu : F =ᵐ[slab s] u.v) :
    ⇑(u.value 0) =ᵐ[volume] fun x => F (0,x) := by
  have ht : Hodge.TimeValue s F u.value :=
    Hodge.TimeValue.congr ⟨u.value_continuous,u.value_joint⟩ hu.symm
  exact ht.classical u.pos hF.continuousOn (left_mem_Icc.mpr u.pos.le)

theorem cap (he : energy s F < ⊤) :
    Bound (1/2) (fun x => F (0,x)) (energy s F).toReal := by
  obtain ⟨u,hu⟩ := (energy_finite_iff F).mp he
  refine Bound.of_size (by norm_num) ENNReal.toReal_nonneg (u.value 0) (initial hF hu) ?_
  rw [ENNReal.ofReal_toReal he.ne,energy_of_ae hu,RealEnergy.size]
  exact le_add_self

omit hF in
theorem value_le (he : energy s F < ⊤) : eLpNorm F 2 (slab s) ≤ energy s F := by
  obtain ⟨u,hu⟩ := (energy_finite_iff F).mp he
  rw [eLpNorm_congr_ae hu,energy_of_ae hu,RealEnergy.size]
  exact le_add_self.trans le_self_add

theorem derivative_le (he : energy s F < ⊤) {v : PlaneEvent} (hv : Direction v) :
    eLpNorm (D J v F) 2 (slab s) ≤ energy s F := by
  obtain ⟨u,hu⟩ := (energy_finite_iff F).mp he
  rw [energy_of_ae hu,RealEnergy.size]
  rw [Sharp.slab_open] at hu
  rcases hv with rfl | ⟨i,rfl⟩
  · have hd := (weak hs hF T).eq_of_source u.time_weak hu
    rw [← Sharp.slab_open] at hd
    rw [eLpNorm_congr_ae hd]
    exact (le_self_add.trans le_self_add).trans le_self_add
  · have hd := (weak hs hF (Z (axis i))).eq_of_source (u.space_weak i) hu
    rw [← Sharp.slab_open] at hd
    rw [eLpNorm_congr_ae hd]
    exact (eLpNorm_mono fun z => PiLp.norm_apply_le (u.dx z) i).trans
      ((le_add_self.trans le_self_add).trans le_self_add)

theorem energy_le {B : ℝ≥0∞} {b : ℝ} (hB : B < ⊤)
    (hv : eLpNorm F 2 (slab s) ≤ B)
    (hd : ∀ v, Direction v → eLpNorm (D J v F) 2 (slab s) ≤ B)
    (hc : Bound (1/2) (fun x => F (0,x)) b) :
    energy s F ≤ 4 * B + ENNReal.ofReal b := by
  let g : PlaneEvent → Gradient 2 V := fun z => WithLp.toLp 2 fun i => D J (Z (axis i)) F z
  have hm (v) := measurable (D_smooth («J» := J) v hF).continuousOn
  have hg (i) : MemLp (fun z => g z i) 2 (slab s) :=
    ⟨hm _,(hd _ (.inr ⟨i,rfl⟩)).trans_lt hB⟩
  have htt := hd T (.inl rfl)
  have hxx : eLpNorm g 2 (slab s) ≤ B + B :=
    gradient_le (fun i => (hg i).1) (fun i => hd _ (.inr ⟨i,rfl⟩))
  obtain ⟨u,hu,ht,hx⟩ := RealEnergy.of_weak hs ⟨measurable hF.continuousOn,hv.trans_lt hB⟩
    ⟨hm T,htt.trans_lt hB⟩ (memLp_piLp_iff.mpr hg) (weak hs hF T)
      (fun i => weak hs hF (Z (axis i)))
  rw [energy_of_ae hu,RealEnergy.size,← eLpNorm_congr_ae ht,← eLpNorm_congr_ae hx,
    ← eLpNorm_congr_ae hu]
  refine add_le_add ((add_le_add (add_le_add htt hxx) hv).trans_eq (by ring)) ?_
  obtain ⟨ha,w,hw,he⟩ := hc
  have hw' : u.value 0 = Hs.realPhysical ha w := Lp.ext ((initial hF hu).trans he.symm)
  rw [hw',realSize_physical,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hw

end Curvature.Optical.Bootstrap.WeakRay.Columns
