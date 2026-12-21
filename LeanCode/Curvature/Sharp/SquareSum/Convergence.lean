import Curvature.Sharp.SquareSum.Physical
import Curvature.Analysis.DominatedNorm

/-!
# Unconditional convergence in weighted Fourier space

For each finite truncation, the error is bounded by the fixed
input on the set where the sum of symbols is not yet one. At any
frequency this set eventually omits that point, even when the
indexing set has gaps.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable (C : Cutoff) {s : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem stored_sum (v : ℕ → L2Class 2 E) (u : L2Class 2 E)
    (h : ∀ j, ⇑(v j) =ᵐ[volume] fun ξ => p C j ξ • u ξ) (A : Finset ℕ) :
    ⇑(∑ j ∈ A, v j) =ᵐ[volume] fun ξ => (∑ j ∈ A, p C j ξ) • u ξ := by
  refine (Lp.coeFn_finsetSum A v).trans ?_
  filter_upwards [ae_all_iff.mpr h] with ξ hξ
  rw [Finset.sum_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => hξ j

theorem stored_contraction (v : ℕ → L2Class 2 E) (u : L2Class 2 E)
    (h : ∀ j, ⇑(v j) =ᵐ[volume] fun ξ => p C j ξ • u ξ) (A : Finset ℕ) :
    ‖∑ j ∈ A, v j‖ ≤ ‖u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [stored_sum C v u h A] with ξ hξ
  rw [hξ,norm_smul,Real.norm_of_nonneg (p_sum_bounds C A ξ).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (p_sum_bounds C A ξ).2

theorem stored_reconstruction (v : ℕ → L2Class 2 E) (u : L2Class 2 E)
    (h : ∀ j, ⇑(v j) =ᵐ[volume] fun ξ => p C j ξ • u ξ) : HasSum v u := by
  let W := fun A : Finset ℕ => {ξ : X | ∑ j ∈ A, p C j ξ ≠ 1}
  have hm (A : Finset ℕ) : MeasurableSet (W A) :=
    (measurableSet_eq_fun
      (Finset.measurable_fun_sum A (fun j _ => (p_smooth C j).continuous.measurable))
      measurable_const).compl
  have ht := (DominatedNorm.tails (by norm_num : (1:ℝ≥0∞) ≤ 2) ENNReal.ofNat_lt_top
    (Lp.memLp u) (l := atTop) hm (.of_forall fun ξ =>
      (p_sum_eventually C ξ).mono fun _ he => not_not.mpr he)).2.1
  change Tendsto (fun A : Finset ℕ => ∑ j ∈ A, v j) atTop (𝓝 u)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) fun A => ?_
  refine eLpNorm_mono_ae ?_
  filter_upwards [stored_sum C v u h A] with ξ hξ
  rw [Pi.sub_apply,hξ]
  by_cases hh : ξ ∈ W A
  · rw [indicator_of_mem hh,show (∑ j ∈ A, p C j ξ) • u ξ - u ξ =
        ((∑ j ∈ A, p C j ξ) - 1) • u ξ by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    have hn := p_sum_bounds C A ξ
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩)
  · rw [not_not.mp hh,one_smul,sub_self,norm_zero]
    exact norm_nonneg _

private theorem stored_mem (j : ℕ) (f : H s E) :
    MemLp (fun ξ => p C j ξ • f.stored ξ) 2 volume := by
  refine (Lp.memLp f.stored).mono
    ((p_smooth C j).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards with ξ
  rw [norm_smul,Real.norm_of_nonneg (p_range C j ξ).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (p_range C j ξ).2

def inOrder (j : ℕ) (f : H s E) : H s E := ⟨(stored_mem C j f).toLp _⟩

theorem inOrder_stored (j : ℕ) (f : H s E) :
    (inOrder C j f).stored =ᵐ[volume] fun ξ => p C j ξ • f.stored ξ :=
  (stored_mem C j f).coeFn_toLp

theorem inOrder_frequency (j : ℕ) (f : H s E) :
    (inOrder C j f).frequency =ᵐ[volume] fun ξ => p C j ξ • f.frequency ξ := by
  filter_upwards [inOrder_stored C j f] with ξ hξ
  rw [Hs.frequency,Hs.frequency,hξ,smul_comm]

theorem inOrder_hasSum (f : H s E) : HasSum (fun j => inOrder C j f) f := by
  let F := Hs.store s 2 E
  have hs := stored_reconstruction C (fun j => F (inOrder C j f)) (F f)
    (fun j => inOrder_stored C j f)
  have ht := hs.map F.symm.toContinuousLinearEquiv.toContinuousLinearMap F.symm.continuous
  simpa only [ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using ht

theorem inOrder_norm (A : Finset ℕ) (f : H s E) :
    ‖∑ j ∈ A, inOrder C j f‖ ≤ ‖f‖ := by
  rw [← (Hs.store s 2 E).norm_map, map_sum]
  exact stored_contraction C _ f.stored (fun j => inOrder_stored C j f) A

end Curvature.Sharp
