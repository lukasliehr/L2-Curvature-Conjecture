import Curvature.Initial.GlobalGram.Shells

/-!
# Unconditional convergence of the input decomposition

For `st:scalar-assembly:global-Gram-thm`, the complements of finite
unions of shells eventually omit every frequency. The exact
tail includes frequencies on the inner sphere.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram
open Angular (Space)
open FIO (Scalar)
open ScalarAssembly (shell shell_sum)
open Bounds (D)

theorem covered (ξ : Space) : ∀ᶠ I : Finset ℕ in atTop, ξ ∈ union I := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (Finset.range (n+1))] with I hI
  by_contra he
  have hh := shell_sum n (fun _ => 1) ξ
  rw [if_pos hn,Finset.sum_eq_zero (fun j hj => indicator_of_notMem
    (show ξ ∉ shell j from fun h => he (mem_union.mpr ⟨j,hI hj,h⟩)) _)] at hh
  exact zero_ne_one hh

theorem part_limit (f : Scalar) :
    Tendsto (fun I : Finset ℕ => (part f I).val) atTop (𝓝 f) := by
  have ht := (DominatedNorm.tails (by norm_num : (1:ℝ≥0∞) ≤ 2) ENNReal.ofNat_lt_top
    (Lp.memLp f) (l := atTop) (fun I => (union_measurable I).compl)
    (.of_forall fun ξ => (covered ξ).mono fun _ he => not_not.mpr he)).2.1
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine ht.congr' (.of_forall fun I => eLpNorm_congr_norm_ae ?_)
  filter_upwards [part_ae f I] with ξ he
  rw [Pi.sub_apply,he]
  by_cases hx : ξ ∈ union I <;> simp [hx]

theorem decomposition (f : Scalar) : HasSum (fun j => (piece f j).val) f := by
  have ht := part_limit f
  simp only [part,Submodule.coe_sum] at ht
  exact ht

theorem dense : Dense (D : Set Scalar) :=
  fun f => mem_closure_of_tendsto (part_limit f) (.of_forall fun I => (part f I).property)

def tail (f : Scalar) (n : ℕ) : Scalar :=
  ((Lp.memLp f).indicator (show MeasurableSet {ξ : Space | 2^n ≤ ‖ξ‖} from measurableSet_le measurable_const
    measurable_norm)).toLp _

theorem tail_ae (f : Scalar) (n : ℕ) :
    ⇑(tail f n) =ᵐ[volume] {ξ : Space | 2^n ≤ ‖ξ‖}.indicator (⇑f) :=
  ((Lp.memLp f).indicator (measurableSet_le measurable_const measurable_norm)).coeFn_toLp

theorem part_tail_le (f : Scalar) {n : ℕ} {I : Finset ℕ} (hI : ∀ j ∈ I, n < j) :
    ‖(part f I).val‖ ≤ ‖tail f n‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [part_ae f I,tail_ae f n] with ξ he ht
  rw [he,ht]
  by_cases hx : ξ ∈ union I
  · rw [indicator_of_mem hx]
    obtain ⟨j,hj,hξ⟩ := mem_union.mp hx
    rw [indicator_of_mem (show ξ ∈ {y : Space | 2 ^ n ≤ ‖y‖} from shell_lower hξ (hI j hj))]
  rw [indicator_of_notMem hx,norm_zero]
  exact norm_nonneg _

end Curvature.Initial.GlobalGram
