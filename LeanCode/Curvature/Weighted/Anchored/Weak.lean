import Curvature.Weighted.Anchored.Projection
import Curvature.Weighted.Anchored.Tests

/-!
# Scalar weak equations of the weighted projection

Every first partial has an H¹ representative. Keep all second
derivatives on the test in the trace and leave one derivative on
the divergence in the source.

See `st:fd204-1:anchored-correction`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis HasWeakDeriv)
open Mixed (unitIndex)

def partial₁ (f : X → ℝ) (i : Fin 3) : X → ℝ := derivative ⊤ (unitIndex i) f

def entry (U : X → X) (j : Fin 3) (x : X) := U x j

def div (Z : X → X) (x : X) := ∑ i, partial₁ (entry Z i) i x

variable {f : X → ℝ} {U Z : X → X}

theorem first_weak (hf : MemA f) (i : Fin 3) :
    HasWeakDeriv volume ⊤ [axis i] f (partial₁ f i) :=
  hf.1.first_weak i

theorem hessian_weak (hf : MemA f) (i j : Fin 3) :
    HasWeakDeriv volume ⊤ [axis j] (partial₁ f i) (fun x => hessian ⊤ f x i j) := by
  have hh := hf.1.first_partial i (α := unitIndex j) (by simp)
  rw [Sobolev.HasWeakPartial,coordinateDirections_unit,add_comm] at hh
  exact hh

theorem hessian_mem (hf : MemA f) : MemLp (hessian ⊤ f) 2 volume := by
  have hm := hf.1.hessian_local.aestronglyMeasurable
  rw [vol_top] at hm
  exact hf.metric_second_mem.2.1.mono hm (.of_forall fun x => (hessian_eq_ordered ⊤ f x).le)

theorem first_mem (hf : MemA f) (i : Fin 3) : First (partial₁ f i) := by
  have hm := (hf.of_le (by decide : 1 ≤ 2)).gradient_mem
  rw [show firstWeight (-1/2) = 0 by norm_num [firstWeight],powWeight_zero] at hm
  exact ⟨hm.eval_piLp i,fun j =>
    ⟨_,hessian_weak hf i j,((hessian_mem hf).eval_piLp i).eval_piLp j⟩⟩

theorem div_mem (hZ : MemA Z) : First (div Z) :=
  First.sum (fun i => partial₁ (entry Z i) i) (fun i => first_mem (vec_mem.mp hZ i) i)

theorem div_pair (hZ : MemA Z) (φ : Test) :
    pairing (div Z) φ = -(∑ i, pairing (entry Z i) (dTest i φ)) := by
  unfold div
  rw [pairing_sum (fun i => partial₁ (entry Z i) i)
    (fun i => (first_mem (vec_mem.mp hZ i) i).integrable),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => pairing_partial (first_weak (vec_mem.mp hZ i) i) φ

theorem trace_pair (hf : MemA f) (φ : Test) :
    pairing (fun x => ∑ i, hessian ⊤ f x i i) φ = testedLap f φ := by
  rw [pairing_sum (fun i x => hessian ⊤ f x i i)
    (fun i => (((hessian_mem hf).eval_piLp i).eval_piLp i).locallyIntegrable (by norm_num))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_partial (hessian_weak hf i i),pairing_partial (first_weak hf i),neg_neg]

theorem source_pair (hZ : MemA Z) (j : Fin 3) (φ : Test) :
    pairing (fun x => ∑ i, hessian ⊤ (entry Z i) x i j) φ = -pairing (div Z) (dTest j φ) := by
  rw [pairing_sum (fun i x => hessian ⊤ (entry Z i) x i j)
    (fun i => (((hessian_mem (vec_mem.mp hZ i)).eval_piLp i).eval_piLp j).locallyIntegrable
      (by norm_num))]
  unfold div
  rw [pairing_sum (fun i => partial₁ (entry Z i) i)
    (fun i => (first_mem (vec_mem.mp hZ i) i).integrable),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => pairing_partial (hessian_weak (vec_mem.mp hZ i) i j) φ

def WeakEquation (U Z : X → X) : Prop :=
  ∀ (j : Fin 3) (φ : Test), testedLap (entry U j) φ = pairing (div Z) (dTest j φ)

theorem weak_equation {L : Source →L[ℝ] Scalar} (hL : Inverts L)
    {u z : Column} (he : project L z = -u) :
    WeakEquation (Hs.repr u) (Hs.repr z) := by
  intro j φ
  have h := (pairing_congr (project_equation L hL z j) φ).trans (source_pair (Hs.mem z) j φ)
  rw [trace_pair (Hs.mem _),he] at h
  have hs : Hs.repr (-u) =ᵐ[vol ⊤] -Hs.repr u := by
    simpa only [neg_one_smul] using Hs.repr_smul (-1:ℝ) u
  have hv : Hs.repr (read j (-u)) =ᵐ[volume] -entry (Hs.repr u) j := by
    rw [← vol_top]
    exact (read_ae j _).trans (hs.mono fun _ hx => congrArg (fun w : X => w j) hx)
  have hh : testedLap (Hs.repr (read j (-u))) φ = -testedLap (entry (Hs.repr u) j) φ := by
    rw [testedLap,testedLap,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairing_congr hv,pairing_neg]
  rw [hh,neg_inj] at h
  exact h

end Curvature.Weighted.Anchored
