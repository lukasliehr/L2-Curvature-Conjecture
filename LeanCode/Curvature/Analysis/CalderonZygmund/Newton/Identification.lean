import Curvature.Analysis.CalderonZygmund.Newton.Multiplier
import Curvature.Analysis.CalderonZygmund.Newton.Tail

/-!
# Identification of the Hessian representative in Fourier space

For Proposition 11.17 (`sc:cz:newton`), part (d), transform the
derivatives of the gradient. Symmetry of the Hessian determines
each entry from its trace, with one common exceptional set.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

private theorem recover (i j : Fin 3) (ξ : X) (B : Fin 3 → ℂ)
    (hs : ∀ a b, (ξ a : ℂ) * B b = (ξ b : ℂ) * B a) :
    (m i j ξ : ℂ) * (∑ k, (ξ k : ℂ) * B k) = (ξ i : ℂ) * B j := by
  by_cases hx : ξ = 0
  · simp [hx]
  have h : ((‖ξ‖^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  rw [m,Complex.ofReal_div,Complex.ofReal_mul,div_mul_eq_mul_div,div_eq_iff h,
    EuclideanSpace.real_norm_sq_eq,Complex.ofReal_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_pow]
  linear_combination (ξ i : ℂ) * (ξ k : ℂ) * hs j k

variable (i j : Fin 3) {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)

def firstClass : L2 := (gradient_mem i hf hk).toLp _
def secondClass : L2 := (potential_hessian_mem i j hf hk).toLp _

theorem hessian_symm : secondClass i j hf hk = secondClass j i hf hk := by
  have he : D i (D j (potential f)) = D j (D i (potential f)) := by
    funext x
    exact Sobolev.directional_perm (j := 2) isOpen_univ
      ((potential_smooth hf hk).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
      (by simp) (List.Perm.swap (axis j) (axis i) []) (mem_univ x)
  apply Lp.ext
  exact (potential_hessian_mem i j hf hk).coeFn_toLp.trans
    ((EventuallyEq.of_eq he).trans (potential_hessian_mem j i hf hk).coeFn_toLp.symm)

theorem trace_class : testClass hf hk = ∑ i, secondClass i i hf hk := by
  apply Lp.ext
  refine (testClass_ae hf hk).trans ?_
  apply EventuallyEq.trans _ (Lp.coeFn_fun_finsetSum Finset.univ _).symm
  filter_upwards [ae_all_iff.mpr (fun k => (potential_hessian_mem k k hf hk).coeFn_toLp)]
    with x hx
  rw [← laplacian_potential hf hk x,laplacian]
  exact Finset.sum_congr rfl fun k _ => (hx k).symm

def gradientFrequency (j : Fin 3) (ξ : X) :=
  (2 * π * Complex.I) * (𝓕 (firstClass j hf hk) : L2) ξ

theorem fourier_hessian :
    (𝓕 (secondClass i j hf hk) : L2) =ᵐ[volume] fun ξ => (ξ i : ℂ) * gradientFrequency hf hk j ξ := by
  have hi : Sobolev.HasWeakDeriv volume ⊤ [axis i]
      (D j (potential f)) (D i (D j (potential f))) :=
    Sobolev.hasWeakDeriv_of_contDiffOn
      ((D_smooth j (potential_smooth hf hk)).of_le (by simp)).contDiffOn _
  have he := (Sobolev.weak_coordinate_fourier i (firstClass j hf hk)
    (secondClass i j hf hk)).mp (hi.congr (ae_restrict_of_ae (gradient_mem j hf hk).coeFn_toLp.symm)
      (ae_restrict_of_ae (potential_hessian_mem i j hf hk).coeFn_toLp.symm))
  filter_upwards [he] with ξ h
  rw [h,← Complex.coe_smul,smul_eq_mul,smul_eq_mul,gradientFrequency]
  ring

theorem T_potential : T i j (testClass hf hk) = secondClass i j hf hk := by
  let H := fun i j => secondClass i j hf hk
  let Q : Fin 3 → L2 := fun k => 𝓕 (H k k)
  have he : 𝓕 (testClass hf hk) = ∑ i, Q i := by
    rw [trace_class hf hk]
    exact map_sum (Lp.fourierTransformₗᵢ X ℂ) (fun k => H k k) Finset.univ
  have hs : (𝓕 (testClass hf hk) : L2) =ᵐ[volume] fun ξ => ∑ i, Q i ξ := by
    rw [he]
    exact Lp.coeFn_fun_finsetSum _ _
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 (T i j (testClass hf hk)) = (𝓕 (secondClass i j hf hk) : L2)
  apply Lp.ext
  filter_upwards [fourier_T i j (testClass hf hk),hs,ae_all_iff.mpr
    (fun a => ae_all_iff.mpr (fun b => fourier_hessian a b hf hk))] with ξ ht hu hv
  have hh (a b) : (ξ a : ℂ) * gradientFrequency hf hk b ξ = (ξ b : ℂ) * gradientFrequency hf hk a ξ := by
    rw [← hv a b,← hv b a,hessian_symm a b hf hk]
  rw [ht,hu,hv]
  simp only [Q,H,hv]
  exact recover i j ξ (fun k => gradientFrequency hf hk k ξ) hh

theorem T_represents :
    ⇑(T i j (testClass hf hk)) =ᵐ[volume] D i (D j (potential f)) := by
  rw [T_potential]
  exact (potential_hessian_mem i j hf hk).coeFn_toLp

end Curvature.Elliptic.CZ
