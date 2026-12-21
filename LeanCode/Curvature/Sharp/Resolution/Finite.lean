import Curvature.Sharp.Resolution.Action

/-!
# Finite sums and localized outputs

Part 5, `st:sharp-a:resolution-def`. The finite Fourier formula is
valid for any set of indices, including the empty set and sets with
gaps. The initial segments have the low-frequency cutoff as symbol.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable (C : Cutoff) {s : ℝ} {N j : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem finite_fourier (A : Finset ℕ) (f : H s E) :
    (𝓕 (∑ j ∈ A, block C j f) : L2Class 2 E) =ᵐ[volume]
      fun ξ => (∑ j ∈ A, p C j ξ) • f.frequency ξ := by
  change ⇑((Lp.fourierTransformₗᵢ X E) (∑ j ∈ A, block C j f)) =ᵐ[volume] _
  rw [map_sum]
  refine (Lp.coeFn_finsetSum A (fun j => (𝓕 (block C j f) : L2Class 2 E))).trans ?_
  filter_upwards [ae_all_iff.mpr fun j => block_fourier C j f] with ξ hξ
  rw [Finset.sum_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => hξ j

theorem partialSum_eq (J : ℕ) (f : H s E) :
    partialSum C J f = ∑ j ∈ Finset.range (J+1), block C j f := by
  apply (Lp.fourierTransformₗᵢ X E).injective
  apply Lp.ext
  refine (partialSum_fourier C J f).trans ?_
  simpa only [telescope] using! (finite_fourier C (Finset.range (J+1)) f).symm

theorem projectLow_eq (J : ℕ) (u : L2Class 2 E) :
    projectLow C J u = ∑ j ∈ Finset.range (J+1), project C j u :=
  partialSum_eq C J ((Hs.zeroEquiv 2 E).symm u)

theorem block_localized (j : ℕ) (f : H s E) : Localized 1 j (block C j f) := by
  filter_upwards [block_fourier C j f] with ξ hξ
  intro h
  rw [hξ,show p C j ξ = 0 from by_contra fun hp => h (p_mem C hp),zero_smul]

theorem enlarged_localized (N j : ℕ) (f : H s E) : Localized (N+1) j (enlarged C N j f) := by
  filter_upwards [enlarged_fourier C N j f] with ξ hξ
  intro h
  rw [hξ,show wide C N j ξ = 0 from by_contra fun hp => h (wide_mem C hp),zero_smul]

theorem project_localized (j : ℕ) (u : L2Class 2 E) : Localized 1 j (project C j u) :=
  block_localized C j ((Hs.zeroEquiv 2 E).symm u)

theorem widen_localized (N j : ℕ) (u : L2Class 2 E) : Localized (N+1) j (widen C N j u) :=
  enlarged_localized C N j ((Hs.zeroEquiv 2 E).symm u)

theorem widen_of_localized {u : L2Class 2 E} (h : Localized N j u) : widen C N j u = u := by
  apply (Lp.fourierTransformₗᵢ X E).injective
  apply Lp.ext
  change (𝓕 (widen C N j u) : L2Class 2 E) =ᵐ[volume] (𝓕 u : L2Class 2 E)
  refine (widen_fourier C N j u).trans ?_
  filter_upwards [h] with ξ hξ
  by_cases hh : ξ ∈ band N j
  · rw [wide_one C hh,one_smul]
  · rw [hξ hh,smul_zero]

theorem widen_block (hN : 1 ≤ N) (j : ℕ) (f : H s E) :
    widen C N j (block C j f) = block C j f :=
  widen_of_localized C ((block_localized C j f).mono hN)

theorem widen_project (hN : 1 ≤ N) (j : ℕ) (u : L2Class 2 E) :
    widen C N j (project C j u) = project C j u :=
  widen_of_localized C ((project_localized C j u).mono hN)

end Curvature.Sharp
