import Curvature.Weighted.Products.Basic

/-!
# Ordered weak products through order two

Part 3, `st:fm016-1:weak-product`. Use the given local Sobolev
classes and the existing multi-index representatives. Both ordered
slots are visible in the product formula, also on the diagonal.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Weighted

open Sobolev Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {f : X → E} {m : X → ℝ}

theorem LocalSobolev.weak_product (hf : LocalSobolev Ω 2 f) (hm : ContDiffOn ℝ ∞ m Ω) :
    LocalSobolev Ω 2 (fun x => m x • f x) ∧
    (∀ i, derivative Ω (unitIndex i) (fun x => m x • f x) =ᵐ[vol Ω]
      fun x => m x • derivative Ω (unitIndex i) f x + fderiv ℝ m x (axis i) • f x) ∧
    ∀ i j, derivative Ω (unitIndex i + unitIndex j) (fun x => m x • f x) =ᵐ[vol Ω]
      fun x => m x • derivative Ω (unitIndex i + unitIndex j) f x +
        fderiv ℝ m x (axis j) • derivative Ω (unitIndex i) f x +
        fderiv ℝ m x (axis i) • derivative Ω (unitIndex j) f x +
        fderiv ℝ (fun z => fderiv ℝ m z (axis i)) x (axis j) • f x := by
  have hp := hf.mul_smooth hm
  have h₁ (i) := (hf.first_weak i).mul_cutoff hm
  have he (i) := (hp.first_weak i).unique (h₁ i)
  refine ⟨hp,he,fun i j => ?_⟩
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ m x (axis i)) Ω :=
    (hm.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
  have hh := ((hf.derivative_step (α := unitIndex i) (by simp) j).mul_cutoff hm).add
    ((hf.first_weak j).mul_cutoff hd)
  have he' := (hp.derivative_step (α := unitIndex i) (by simp) j).eq_of_source hh (he i)
  exact he'.trans (Eventually.of_forall fun x => by simp only [add_assoc])

theorem LocalSobolev.weak_product_diagonal (hf : LocalSobolev Ω 2 f)
    (hm : ContDiffOn ℝ ∞ m Ω) (i : Fin 3) :
    derivative Ω (unitIndex i + unitIndex i) (fun x => m x • f x) =ᵐ[vol Ω]
      fun x => m x • derivative Ω (unitIndex i + unitIndex i) f x +
        (2 * fderiv ℝ m x (axis i)) • derivative Ω (unitIndex i) f x +
        fderiv ℝ (fun z => fderiv ℝ m z (axis i)) x (axis i) • f x := by
  apply ((hf.weak_product hm).2.2 i i).trans
  exact Eventually.of_forall fun x => by simp only [two_mul,add_smul,add_assoc]

end Curvature.Weighted
