import Curvature.Extension.Ball.Density
import Curvature.Extension.Classical.Words
import Curvature.Sobolev.RealSobolev

/-!
# Ordered square sums on balls

For `st:fourier:ball-sobolev` the Hessian counts both orders of a mixed
partial. We pass through an arbitrary Cartesian family of weak
representatives and use uniqueness separately for each ordered word.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sobolev.Ball

open Curvature.Extension.Ball.Density
open Curvature.Extension.Classical (Word toIndex)

abbrev X := Domain 3
abbrev Region := Opens X

variable {E : Type*} [NormedAddCommGroup E]
    {Ω : Region} {f : X → E} {G : X → Gradient 3 E} {T : X → Hessian 3 E} {m : ℕ}

def size (Ω : Region) (f : X → E) := (eLpNorm f 2 (volume.restrict (Ω : Set X))).toReal

def Q (Ω : Region) (m : ℕ) (f : X → E) (G : X → Gradient 3 E) (T : X → Hessian 3 E) :=
  Real.sqrt (size Ω f ^ 2 + (if 1 ≤ m then size Ω G ^ 2 else 0) +
    if 2 ≤ m then size Ω T ^ 2 else 0)

theorem size_nonneg (Ω : Region) (f : X → E) : 0 ≤ size Ω f := ENNReal.toReal_nonneg

private theorem l2_sq (μ : Measure X) (f : X → E) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

theorem size_array {d : ℕ} (h : X → Gradient d E)
    (hh : MemLp h 2 (volume.restrict (Ω : Set X))) :
    size Ω h ^ 2 = ∑ i, size Ω (fun x => h x i) ^ 2 := by
  let μ : Measure X := volume.restrict (Ω : Set X)
  have heq : eLpNorm h 2 μ ^ 2 = ∑ i, eLpNorm (fun x => h x i) 2 μ ^ 2 := by
    simp only [l2_sq]
    rw [← lintegral_finsetSum' _ (fun i _ => (hh.eval_piLp i).1.enorm.pow_const _)]
    refine lintegral_congr fun x => ?_
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have he' := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top (hh.eval_piLp i).2.ne)] at he'
  simpa only [size, ENNReal.toReal_pow, μ] using he'

theorem size_congr {f g : X → E} (h : f =ᵐ[volume.restrict (Ω : Set X)] g) :
    size Ω f = size Ω g := congrArg ENNReal.toReal (eLpNorm_congr_ae h)

private theorem sum_axis (u : Weighted.StringIndex 1 → ℝ) :
    ∑ i, u i = ∑ i : Fin 3, u ![i] := by
  rw [← (Fin.consEquiv (fun _ : Fin 1 => Fin 3)).sum_comp u, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  exact sum_congr rfl fun i _ => congrArg u (by funext j; fin_cases j; rfl)

private theorem sum_pair (u : Weighted.StringIndex 2 → ℝ) :
    ∑ i, u i = ∑ i : Fin 3, ∑ j : Fin 3, u ![i,j] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 => Fin 3)).sum_comp u, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_axis]
  exact sum_congr rfl fun j _ => congrArg u (by funext k; fin_cases k <;> rfl)

variable [NormedSpace ℝ E] [CompleteSpace E] {U : MultiIndex 3 → X → E}

theorem word_zero (h : CartesianData Ω m 2 f U) :
    (∑ σ : Weighted.StringIndex 0, size Ω (U (Weighted.multiplicity σ)) ^ 2) =
      size Ω f ^ 2 := by
  rw [Fintype.sum_unique]
  have hw := (h.word [] (by simp)).1
  have he : Weighted.multiplicity (default : Weighted.StringIndex 0) = multiplicity [] := by
    funext j
    simp [Weighted.multiplicity, multiplicity]
  erw [he]
  exact congrArg (· ^ 2) (size_congr (weakDeriv_nil_iff.mp hw).2.symm)

theorem word_one (h : OrderedData Ω m 2 f G T) (hu : CartesianData Ω m 2 f U) (hm : 1 ≤ m) :
    (∑ σ : Weighted.StringIndex 1, size Ω (U (Weighted.multiplicity σ)) ^ 2) =
      size Ω G ^ 2 := by
  rw [sum_axis, size_array _ h.first]
  refine sum_congr rfl fun i _ => ?_
  have hw := (hu.word [i] hm).1.unique ((h.gradient hm).2 i)
  have he : Weighted.multiplicity ![i] = multiplicity [i] := by
    funext k
    simp [Weighted.multiplicity, List.ofFn_succ, multiplicity]
  rw [he]
  exact congrArg (· ^ 2) (size_congr hw)

theorem word_two (h : OrderedData Ω m 2 f G T) (hu : CartesianData Ω m 2 f U) (hm : 2 ≤ m) :
    (∑ σ : Weighted.StringIndex 2, size Ω (U (Weighted.multiplicity σ)) ^ 2) =
      size Ω T ^ 2 := by
  rw [sum_pair, size_array _ h.second]
  refine sum_congr rfl fun i _ => ?_
  rw [size_array _ (h.second.eval_piLp i)]
  refine sum_congr rfl fun j _ => ?_
  have hw := (hu.word [i,j] hm).1.unique (h.hessian hm i j)
  have he : Weighted.multiplicity ![i,j] = multiplicity [i,j] := by
    funext k
    simp [Weighted.multiplicity, List.ofFn_succ, multiplicity]
  rw [he]
  exact congrArg (· ^ 2) (size_congr hw)

theorem Q_words (h : OrderedData Ω m 2 f G T) (hu : CartesianData Ω m 2 f U) (hm : m ≤ 2) :
    Q Ω m f G T ^ 2 = ∑ σ : Word m, size Ω (U (toIndex σ).val) ^ 2 := by
  rw [Q, Real.sq_sqrt (by split_ifs <;> positivity), Fintype.sum_sigma]
  simp only [toIndex]
  interval_cases m
  · simpa using (word_zero hu).symm
  · rw [Fin.sum_univ_two]
    symm
    exact (congrArg₂ (· + ·) (word_zero hu) (word_one h hu le_rfl)).trans (by simp)
  · rw [Fin.sum_univ_three]
    symm
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (word_zero hu) (word_one h hu (by decide)))
      (word_two h hu le_rfl)).trans (by simp)

end Curvature.Sobolev.Ball
