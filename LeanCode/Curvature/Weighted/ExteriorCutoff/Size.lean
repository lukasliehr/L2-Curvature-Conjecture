import Curvature.Weighted.ExteriorCutoff.Product
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Sum of the weighted ordered derivative sizes

For `st:fd204-1:exterior-cutoff` the sum of L² sizes is finite
exactly when the original weighted norm is finite. We identify both
ordered arrays with the classical ones on the specified open region.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Sobolev (axis classicalGradient Gradient)
open Elliptic (classicalHessian classicalGradient_smooth)
open FilledMetric (χ χR θR)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {r : ℝ} {x : X}

open Extension.Ball.Density (D₁ D₂ H_apply)

variable {Ω : Region} {s : ℕ} {d : ℝ}

def size (Ω : Region) (d : ℝ) (f : X → E) := eLpNorm (powWeight d f) 2 (vol Ω)

def total (Ω : Region) (s : ℕ) (f : X → E) : ℝ≥0∞ :=
  ∑ j : Fin (s+1), size Ω ((j.val : ℝ) + 1 - s) (ordered Ω j.val f)

theorem local_all (hf : ContDiffOn ℝ ∞ f Ω) (s : ℕ) : LocalSobolev Ω s f :=
  classical_localSobolev (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl s))

theorem first_weak (hf : ContDiffOn ℝ ∞ f Ω) : Sobolev.HasWeakGradient Ω f (D₁ f) :=
  ⟨hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    fun i => Sobolev.hasWeakDeriv_of_contDiffOn (hf.of_le (by simp)) (axis i)⟩

theorem second_weak (hf : ContDiffOn ℝ ∞ f Ω) : Elliptic.WeakHessian Ω f (D₂ f) := by
  apply (Elliptic.weak_hessian_iff (first_weak hf)).mpr
  intro i j
  have hd : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y (axis j)) Ω :=
    ((hf.fderiv_of_isOpen Ω.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
      contDiffOn_const).of_le (by simp)
  refine (Sobolev.hasWeakDeriv_of_contDiffOn (μ := volume) hd (axis i)).congr
    EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  exact H_apply (hf.contDiffAt (Ω.isOpen.mem_nhds hy)) (axis i) (axis j)

variable [CompleteSpace E]

theorem finite_iff (hf : LocalSobolev Ω s f) :
    total Ω s f < ⊤ ↔ MemWeighted Ω s (s - 5/2) f := by
  have hh : total Ω s f < ⊤ ↔ orderedAt weight Ω s (s - 5/2) f < ⊤ := by
    rw [total,orderedAt,ENNReal.rpow_lt_top_iff_of_pos (by positivity),
      ENNReal.sum_lt_top,ENNReal.sum_lt_top]
    simp only [ENNReal.pow_lt_top_iff,Finset.mem_univ,true_implies,size,show (2:ℕ) ≠ 0 from by decide,or_false]
    exact forall_congr' fun j => by
      rw [show (j.val:ℝ) - (s-5/2) - 3/2 = j.val + 1 - s from by ring]
      rfl
  rw [hh]
  obtain ⟨hl,hu⟩ := ordered_weight_comparison hf ((s:ℝ) - 5/2)
  exact ⟨fun h => ⟨hf,hl.trans_lt h⟩,fun h => hu.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩

omit [CompleteSpace E] in
theorem zero_size (Ω : Region) (d : ℝ) (f : X → E) :
    size Ω d (ordered Ω 0 f) = size Ω d f :=
  eLpNorm_congr_norm_ae (.of_forall fun y => by
    rw [powWeight_norm,powWeight_norm]
    congr 1
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp)

theorem first_size (hf : ContDiffOn ℝ ∞ f Ω) (d : ℝ) :
    size Ω d (ordered Ω 1 f) = size Ω d (D₁ f) := by
  apply eLpNorm_congr_norm_ae
  filter_upwards [(local_all hf 1).gradient_unique (first_weak hf)] with y hy
  rw [powWeight_norm,powWeight_norm,← gradient_eq_ordered,hy]

theorem second_size (hf : ContDiffOn ℝ ∞ f Ω) (d : ℝ) :
    size Ω d (ordered Ω 2 f) = size Ω d (D₂ f) := by
  apply eLpNorm_congr_norm_ae
  filter_upwards [(local_all hf 2).hessian_unique (second_weak hf)] with y hy
  rw [powWeight_norm,powWeight_norm,← hessian_eq_ordered,hy]

theorem total_one (hf : ContDiffOn ℝ ∞ f Ω) :
    total Ω 1 f = size Ω 0 f + size Ω 1 (D₁ f) := by
  rw [total,Fin.sum_univ_two]
  norm_num
  rw [show (0:Fin 2).val = 0 from rfl,show (1:Fin 2).val = 1 from rfl,zero_size,first_size hf]

theorem total_two (hf : ContDiffOn ℝ ∞ f Ω) :
    total Ω 2 f = size Ω (-1) f + size Ω 0 (D₁ f) + size Ω 1 (D₂ f) := by
  rw [total,Fin.sum_univ_three]
  norm_num
  rw [show (0:Fin 3).val = 0 from rfl,show (1:Fin 3).val = 1 from rfl,
    show (2:Fin 3).val = 2 from rfl,zero_size,first_size hf,second_size hf]

end Curvature.Weighted.ExteriorCutoff
