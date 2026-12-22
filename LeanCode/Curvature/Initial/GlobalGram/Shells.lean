import Curvature.Initial.ScalarPackets.Tests
import Curvature.Analysis.DominatedNorm

/-!
# The scalar dyadic partition on the full frequency space

For `st:scalar-assembly:global-Gram-thm`, cut arbitrary L² inputs
by the same half-open shells as on the operator domain. Each
individual piece lies in the domain, as does each finite sum.
Its representative is the indicator of the selected shells.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram
open Angular (Space)
open FIO (Scalar)
open ScalarAssembly (shell measurable_shell shell_sum block block_ae)
open Bounds (D)

theorem shell_upper {j : ℕ} {ξ : Space} (h : ξ ∈ shell j) : ‖ξ‖ < 2 ^ j := by
  cases j with
  | zero => simpa only [pow_zero] using (show ‖ξ‖ < 1 from h)
  | succ j => exact h.2

theorem shell_lower {j k : ℕ} {ξ : Space} (h : ξ ∈ shell j) (hlt : k < j) : 2 ^ k ≤ ‖ξ‖ := by
  cases j with
  | zero => omega
  | succ j => exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_of_lt_succ hlt)).trans h.1

theorem shell_unique {j k : ℕ} {ξ : Space} (hj : ξ ∈ shell j) (hk : ξ ∈ shell k) :
    j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact ((shell_upper hj).not_ge (shell_lower hk h)).elim
  · exact h
  exact ((shell_upper hk).not_ge (shell_lower hj h)).elim

def piece (f : Scalar) (j : ℕ) : D :=
  ⟨((Lp.memLp f).indicator (measurable_shell j)).toLp _,2^j,by positivity,by
    filter_upwards [((Lp.memLp f).indicator (measurable_shell j)).coeFn_toLp] with ξ he hξ
    exact he.trans (indicator_of_notMem (fun h => hξ.not_ge (shell_upper h).le) _)⟩

theorem piece_ae (f : Scalar) (j : ℕ) :
    ⇑(piece f j).val =ᵐ[volume] (shell j).indicator (⇑f) :=
  ((Lp.memLp f).indicator (measurable_shell j)).coeFn_toLp

theorem piece_block (f : D) (j : ℕ) : piece f.val j = block j f :=
  Subtype.ext (Lp.ext ((piece_ae _ _).trans (block_ae _ _).symm))

def union (I : Finset ℕ) := ⋃ j ∈ I, shell j

theorem union_measurable (I : Finset ℕ) : MeasurableSet (union I) :=
  MeasurableSet.biUnion I.countable_toSet fun j _ => measurable_shell j

theorem mem_union {I : Finset ℕ} {ξ : Space} :
    ξ ∈ union I ↔ ∃ j ∈ I, ξ ∈ shell j := by simp [union]

def part (f : Scalar) (I : Finset ℕ) : D := ∑ j ∈ I, piece f j

theorem part_ae (f : Scalar) (I : Finset ℕ) :
    ⇑(part f I).val =ᵐ[volume] (union I).indicator (⇑f) := by
  unfold part
  rw [Submodule.coe_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (piece_ae f)] with ξ he
  simp only [he]
  by_cases hx : ξ ∈ union I
  · obtain ⟨j,hj,hξ⟩ := mem_union.mp hx
    rw [indicator_of_mem hx,Finset.sum_eq_single_of_mem j hj,indicator_of_mem hξ]
    exact fun k _ hkj => indicator_of_notMem (fun h => hkj (shell_unique h hξ)) _
  rw [indicator_of_notMem hx]
  exact Finset.sum_eq_zero fun j hj => indicator_of_notMem
    (fun h => hx (mem_union.mpr ⟨j,hj,h⟩)) _

theorem norm_part_le (f : Scalar) (I : Finset ℕ) : ‖(part f I).val‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [part_ae f I] with ξ he
  rw [he]
  by_cases hx : ξ ∈ union I
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx,norm_zero]
  exact norm_nonneg _

theorem block_part (f : Scalar) {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) :
    block j (part f I) = piece f j := by
  apply Subtype.ext
  apply Lp.ext
  refine (block_ae _ _).trans (EventuallyEq.trans ?_ (piece_ae _ _).symm)
  filter_upwards [part_ae f I] with ξ he
  by_cases hx : ξ ∈ shell j
  · rw [indicator_of_mem hx,he,indicator_of_mem (mem_union.mpr ⟨j,hj,hx⟩),indicator_of_mem hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

theorem orthogonal (f : Scalar) {j k : ℕ} (hjk : j ≠ k) :
    ⟪(piece f j).val,(piece f k).val⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [piece_ae f j,piece_ae f k] with ξ hj hk
  by_cases h : ξ ∈ shell j
  · rw [hk,indicator_of_notMem (show ξ ∉ shell k from
      fun t => hjk (shell_unique h t)),inner_zero_right,Pi.zero_apply]
  rw [hj,indicator_of_notMem h,inner_zero_left,Pi.zero_apply]

theorem norm_part_sq (f : Scalar) (I : Finset ℕ) :
    ‖(part f I).val‖ ^ 2 = ∑ j ∈ I, ‖(piece f j).val‖ ^ 2 := by
  rw [part,Submodule.coe_sum,@norm_sq_eq_re_inner ℂ,sum_inner]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem j hj,@norm_sq_eq_re_inner ℂ]
  exact fun k _ hkj => orthogonal f hkj.symm

theorem sum_sq_le (f : Scalar) (I : Finset ℕ) :
    (∑ j ∈ I, ‖(piece f j).val‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  rw [← norm_part_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_part_le _ _) 2

end Curvature.Initial.GlobalGram
