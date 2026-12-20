import Curvature.Extension.Classical.Interior.Shift
import Curvature.Extension.Radial.RightInverse
import Curvature.Extension.Ball.Comparison

/-!
# Compact shell estimates in the ordered norms

A uniform bound on the ordinary derivatives of a smooth compact field
on the fixed shell controls its ordered Hilbert norm. We use the actual
weighted L² norm of each scalar multiplier restricted to the shell ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior.Kernels

open Weighted

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → F} {s : ℕ} {ν E : ℝ}

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem shell_compact (ht : tsupport f ⊆ (shellG : Set X)) : HasCompactSupport f :=
  (isCompact_closedBall (0 : X) 8).of_isClosed_subset (isClosed_tsupport _)
    (fun _ hx => mem_closedBall_zero_iff.mpr (ht hx).2.le)

def restrictedWeight (ν : ℝ) (a : Index) :=
  (closedBall (0 : X) 8).indicator (Classical.multiplier ν a)

theorem weight_mem (ν : ℝ) (a : Index) : MemLp (restrictedWeight ν a) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_closedBall).mpr
    (memLp_compact (isCompact_closedBall _ _) (continuous_multiplier ν a))

def weightCost (ν : ℝ) (a : Index) : ℝ := (eLpNorm (restrictedWeight ν a) 2 volume).toReal

theorem term_bound (hf : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ (shellG : Set X))
    (ν : ℝ) (a : Index) (hE : 0 ≤ E) (hb : ∀ x ∈ tsupport f, ‖iteratedFDeriv ℝ (degree a) f x‖ ≤ E) :
    termNorm ⊤ ν a f ≤ ENNReal.ofReal (weightCost ν a) * ENNReal.ofReal E := by
  rw [weightCost, ENNReal.ofReal_toReal (weight_mem ν a).2.ne, mul_comm, termNorm, vol_top]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards [Radial.on_volume (Ball.classical_partial (Ω := ⊤) hf.contDiffOn a)]
    with x hx
  rw [term, hx, norm_smul]
  have hc := Ball.coordinate_le_iteratedFDeriv a (hf.contDiffAt (x := x))
  by_cases hm : x ∈ tsupport f
  · have hs : x ∈ closedBall (0 : X) 8 := mem_closedBall_zero_iff.mpr (ht hm).2.le
    rw [restrictedWeight, indicator_of_mem hs, mul_comm E]
    exact mul_le_mul_of_nonneg_left (hc.trans (hb x hm)) (norm_nonneg _)
  have he : iteratedFDeriv ℝ (degree a) f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hm (tsupport_iteratedFDeriv_subset _ h))
  rw [he, norm_zero] at hc
  rw [le_antisymm hc (norm_nonneg _), mul_zero]
  exact mul_nonneg hE (norm_nonneg _)

theorem smooth_member (hf : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ (shellG : Set X))
    (s : ℕ) (ν : ℝ) : Mem ⊤ s ν f := by
  have hh := ENat.natCast_le_of_coe_top_le_withTop le_rfl s
  refine ⟨classical_localSobolev (hf.of_le hh).contDiffOn,
    multiNorm_finite_iff.mpr fun a => ?_⟩
  obtain ⟨C, hC⟩ := compact_jets hf (shell_compact ht)
  exact (term_bound hf ht ν a.val ((norm_nonneg _).trans (hC _ 0 (mem_univ _)))
    (fun x _ => hC _ x (mem_univ _))).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

def orderedCost (s : ℕ) (ν : ℝ) :=
  Real.sqrt s.factorial * (∑ a : JetIndex s, weightCost ν a.val)

theorem orderedCost_nonneg (s : ℕ) (ν : ℝ) : 0 ≤ orderedCost s ν :=
  mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem smooth_bound (hf : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ (shellG : Set X))
    (hE : 0 ≤ E) (hb : ∀ n : ℕ, n ≤ s → ∀ x ∈ tsupport f, ‖iteratedFDeriv ℝ n f x‖ ≤ E)
    (ν : ℝ) : orderedNorm ⊤ s ν f ≤ ENNReal.ofReal (orderedCost s ν * E) := by
  have h := (ordered_comparison ⊤ s ν f).2.trans
    (mul_le_mul_right (sum_comparison ⊤ s ν f).1 _)
  refine h.trans ?_
  rw [ENNReal.ofReal_mul (orderedCost_nonneg _ _), orderedCost, ENNReal.ofReal_mul
    (Real.sqrt_nonneg _), mul_assoc, ENNReal.ofReal_sum_of_nonneg
      (fun a _ => show 0 ≤ weightCost ν (a : JetIndex s).val from ENNReal.toReal_nonneg),
    Finset.sum_mul]
  exact mul_le_mul_right (Finset.sum_le_sum fun a _ =>
    term_bound hf ht ν a.val hE (hb _ (Weighted.mem_indices.mp a.property))) _

end Curvature.Extension.Classical.Interior.Kernels
