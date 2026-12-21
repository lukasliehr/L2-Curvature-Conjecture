import Curvature.Analysis.CalderonZygmund.CutoffStep.Identity

/-!
# The cost of the product-rule correction

For each exponent use the full array estimate before extracting
a column. The nine choices of column and input, the trace and the
undifferentiated error cost at most 18 + 2 + 1 in units of MΛ.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.CutoffStep
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Frozen (Data trace curl Rows)

variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

variable {q M : ℝ≥0∞} {E : X → Hessian}

theorem scalar_cost {f : X → ℂ} (hΛ : 0 ≤ Λ) (he : ∀ x, ‖f x‖ ≤ 2 * Λ * ‖E x‖)
    {g : X → Hessian} (hg : eLpNorm g q volume ≤ M * eLpNorm f q volume) :
    eLpNorm g q volume ≤ 2 * (M * ENNReal.ofReal Λ * eLpNorm E q volume) := by
  refine hg.trans ((mul_le_mul_right
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) q) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul' hΛ,ENNReal.ofReal_ofNat]
  ring

theorem correction_bound (hq : 1 ≤ q) (hM : 1 ≤ M * ENNReal.ofReal Λ)
    (ht : ∀ f, MemLp f 2 volume → MemLp f q volume →
      MemLp (h.action f) q volume ∧ eLpNorm (h.action f) q volume ≤ M * eLpNorm f q volume)
    (he : MemLp E 2 volume) (hE : MemLp E q volume) :
    MemLp (correction h E) q volume ∧ eLpNorm (correction h E) q volume ≤
      21 * M * ENNReal.ofReal Λ * eLpNorm E q volume := by
  let L := M * ENNReal.ofReal Λ * eLpNorm E q volume
  have hp := (h.positive.trans_le h.order).le
  have hw (a : Fin 3 × Fin 3) : MemLp (contribution h E a) q volume ∧
      eLpNorm (contribution h E a) q volume ≤ 2 * L := by
    obtain ⟨hm,hb⟩ := ht _ (Frozen.curl_mem A a.1 a.2 he) (Frozen.curl_mem A a.1 a.2 hE)
    exact ⟨column_mem _ _ hm,(eLpNorm_mono (fun _ => column_le _ _ _)).trans
      (scalar_cost hp (fun x => curl_le h a.1 a.2 (E x)) hb)⟩
  have hu : MemLp (∑ a, contribution h E a) q volume :=
    memLp_finsetSum' _ fun a _ => (hw a).1
  have hv : eLpNorm (∑ a, contribution h E a) q volume ≤ 9 * (2 * L) := by
    refine (eLpNorm_sum_le (fun a _ => (hw a).1.1) hq).trans ?_
    exact (Finset.sum_le_sum (fun a _ => (hw a).2)).trans_eq (by simp [nsmul_eq_mul])
  obtain ⟨hm,hb⟩ := ht _ (Frozen.trace_mem A he) (Frozen.trace_mem A hE)
  have hc : eLpNorm (h.action (fun x => trace A (E x))) q volume ≤ 2 * L :=
    scalar_cost hp (fun x => (Frozen.trace_bound A (E x)).trans
      (mul_le_mul_of_nonneg_right (matrix_le h) (norm_nonneg _))) hb
  refine ⟨(hm.sub hE).add hu,(eLpNorm_add_le (hm.sub hE).1 hu.1 hq).trans ?_⟩
  refine (add_le_add ((eLpNorm_sub_le hm.1 hE.1 hq).trans
    (add_le_add hc (le_mul_of_one_le_left zero_le hM))) hv).trans_eq ?_
  unfold L
  ring

end Curvature.Elliptic.CZ.CutoffStep
