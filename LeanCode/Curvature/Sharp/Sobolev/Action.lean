import Curvature.Sharp.Sobolev.Dual
import Curvature.Sobolev.VectorDistribution

/-!
# The Sobolev element acts by the original integral

Use a conjugated scalar Schwartz test times an arbitrary target
vector in Fourier duality. This gives the vector identity, and
in particular the coordinate identity for every basis vector.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


open Curvature.Sobolev (kernel kernel_conj integrable_kernel_smul schwartz_integrals)
variable [InnerProductSpace ℂ E] [CompleteSpace E] {h : X → E}

def conjugateTest (φ : 𝓢(X,ℂ)) (y : E) : 𝓢(X,E) :=
  SchwartzMap.postcompCLM
    (((ContinuousLinearMap.toSpanSingleton ℂ y).restrictScalars ℝ).comp
      Complex.conjCLE.toContinuousLinearMap) φ

omit [CompleteSpace E] in
theorem conjugateTest_apply (φ : 𝓢(X,ℂ)) (y : E) (x : X) :
    conjugateTest φ y x = conj (φ x) • y := rfl

theorem fourier_conjugateTest (φ : 𝓢(X,ℂ)) (y : E) (ξ : X) :
    𝓕 (conjugateTest φ y) ξ = conj (𝓕 φ (-ξ)) • y := by
  let L := ((ContinuousLinearMap.toSpanSingleton ℂ y).restrictScalars ℝ).comp
    Complex.conjCLE.toContinuousLinearMap
  have he : 𝓕 φ (-ξ) = 𝓕⁻ φ ξ := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,SchwartzMap.fourier_coe]
  change 𝓕 (conjugateTest φ y) ξ = L (𝓕 φ (-ξ))
  rw [he,(schwartz_integrals _ ξ).1,(schwartz_integrals φ ξ).2,
    ← L.integral_comp_comm (integrable_kernel_smul φ.integrable (2*π) ξ)]
  apply integral_congr_ae
  filter_upwards with x
  change kernel (-2*π) x ξ • conjugateTest φ y x = conj (kernel (2*π) x ξ * φ x) • y
  rw [conjugateTest_apply,map_mul,kernel_conj,mul_smul]

private theorem inner_left_integral {v : X → E} (hv : Integrable v) (y : E) :
    ⟪∫ ξ, v ξ,y⟫_ℂ = ∫ ξ, ⟪v ξ,y⟫_ℂ := by
  rw [← inner_conj_symm,← integral_inner hv,← integral_conj]
  exact integral_congr_ae (.of_forall fun _ => inner_conj_symm _ _)

theorem action_test (u : H (-s) E) (φ : 𝓢(X,ℂ)) (y : E) :
    ⟪Hs.action (-s) u φ,y⟫_ℂ =
      Hs.duality s 2 E u (Hs.ofSchwartz s (conjugateTest φ y)) := by
  rw [Hs.duality_apply,Hs.action_integral,inner_left_integral (Hs.integrable_action u φ)]
  apply integral_congr_ae
  filter_upwards [Hs.frequency_ofSchwartz s (conjugateTest φ y)] with ξ hξ
  rw [Sobolev.pairing,hξ,fourier_conjugateTest,inner_smul_right,inner_smul_left]

omit [CompleteSpace E] in
theorem test_integrable (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s)))
    (φ : 𝓢(X,ℂ)) : Integrable (fun x => φ x • h x) := by
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (p s)) (ENNReal.ofReal (q s)) :=
    (dual_exponents hs).ennrealOfReal
  exact memLp_one_iff_integrable.mp (hh.smul (φ.memLp (ENNReal.ofReal (p s))))

theorem negative_action (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s)))
    (φ : 𝓢(X,ℂ)) : Hs.action (-s) (negative hs hh) φ = ∫ x, φ x • h x := by
  apply ext_inner_right ℂ
  intro y
  rw [action_test,negative_duality,Hs.physical_ofSchwartz,
    inner_left_integral (test_integrable hs hh φ)]
  apply integral_congr_ae
  filter_upwards [(conjugateTest φ y).coeFn_toLp 2] with x hx
  rw [hx,conjugateTest_apply,inner_smul_right,inner_smul_left]

theorem action_ext {u v : H s E} (he : ∀ φ : 𝓢(X,ℂ), Hs.action s u φ = Hs.action s v φ) :
    u = v := by
  apply sub_eq_zero.mp
  apply Hs.action_separates
  intro φ
  rw [map_sub]
  exact sub_eq_zero.mpr (he φ)

theorem negative_unique (hs : s ∈ Ioo (0:ℝ) 1) (hh : MemLp h (ENNReal.ofReal (q s))) :
    ∃! u : H (-s) E, ∀ φ : 𝓢(X,ℂ), Hs.action (-s) u φ = ∫ x, φ x • h x :=
  ⟨negative hs hh,negative_action hs hh,fun _ hu =>
    action_ext fun φ => (hu φ).trans (negative_action hs hh φ).symm⟩

end Curvature.Sharp.PlaneSobolev
