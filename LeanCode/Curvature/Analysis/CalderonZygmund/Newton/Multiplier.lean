import Curvature.Analysis.CalderonZygmund.Setting.Hessian
import Curvature.Analysis.CalderonZygmund.Setting.Symbols
import Curvature.Sobolev.WeakFourier

/-!
# Hessian and Laplacian on compact smooth functions

For Proposition 11.17 (`sc:cz:newton`), part (d), the Fourier symbols
carry the common normalization (2πi)². The product identity below
also holds at zero, even before passing to classes.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

variable (i j : Fin 3) {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)

def testClass : L2 := (hf.continuous.memLp_of_hasCompactSupport hk).toLp f

theorem testClass_ae : ⇑(testClass hf hk) =ᵐ[volume] f :=
  (hf.continuous.memLp_of_hasCompactSupport hk).coeFn_toLp

theorem fourier_second :
    let H : L2 := (hessian_mem i j hf hk).toLp _
    (𝓕 H : L2) =ᵐ[volume] fun ξ => ((ξ i * ξ j : ℝ) : ℂ) *
      ((2 * π * Complex.I)^2 * (𝓕 (testClass hf hk) : L2) ξ) := by
  intro H
  have hj : Sobolev.HasWeakDeriv volume ⊤ [axis j] f (D j f) :=
    Sobolev.hasWeakDeriv_of_contDiffOn (hf.of_le (by simp)).contDiffOn _
  have hi : Sobolev.HasWeakDeriv volume ⊤ [axis i] (D j f) (D i (D j f)) :=
    Sobolev.hasWeakDeriv_of_contDiffOn ((D_smooth j hf).of_le (by simp)).contDiffOn _
  have he := (Sobolev.weakDeriv_iff_fourier [axis j,axis i] (testClass hf hk) H).mp
    ((hj.append hi).congr (ae_restrict_of_ae (testClass_ae hf hk).symm)
      (ae_restrict_of_ae (hessian_mem i j hf hk).coeFn_toLp.symm))
  filter_upwards [he] with ξ h
  rw [h]
  simp [Sobolev.symbol,axis,EuclideanSpace.inner_single_right]
  ring

theorem fourier_laplacian :
    let g : L2 := (laplacian_mem hf hk).toLp _
    (𝓕 g : L2) =ᵐ[volume] fun ξ => ((‖ξ‖^2 : ℝ) : ℂ) *
      ((2 * π * Complex.I)^2 * (𝓕 (testClass hf hk) : L2) ξ) := by
  intro g
  let H : Fin 3 → L2 := fun i => (hessian_mem i i hf hk).toLp _
  have he : g = ∑ i, H i := by
    apply Lp.ext
    refine (laplacian_mem hf hk).coeFn_toLp.trans ?_
    apply EventuallyEq.trans _ (Lp.coeFn_fun_finsetSum Finset.univ H).symm
    filter_upwards [ae_all_iff.mpr (fun i => (hessian_mem i i hf hk).coeFn_toLp)] with x hx
    exact Finset.sum_congr rfl fun i _ => (hx i).symm
  have hu : 𝓕 g = ∑ i, (𝓕 (H i) : L2) := by
    rw [he]
    exact map_sum (Lp.fourierTransformₗᵢ X ℂ) H Finset.univ
  rw [hu]
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => fourier_second i i hf hk)] with ξ hξ
  rw [EuclideanSpace.real_norm_sq_eq,Complex.ofReal_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [sq]; exact hξ i

theorem T_laplacian :
    T i j ((laplacian_mem hf hk).toLp _) = (hessian_mem i j hf hk).toLp _ := by
  let g : L2 := (laplacian_mem hf hk).toLp _
  let H : L2 := (hessian_mem i j hf hk).toLp _
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 (T i j g) = (𝓕 H : L2)
  apply Lp.ext
  filter_upwards [fourier_T i j g,fourier_laplacian hf hk,fourier_second i j hf hk] with ξ h₀ h₁ h₂
  have hm : m i j ξ * ‖ξ‖^2 = ξ i * ξ j := by
    by_cases h : ξ = 0
    · simp [h]
    · exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  rw [h₀,h₁,h₂,← mul_assoc,← Complex.ofReal_mul,hm]

end Curvature.Elliptic.CZ
