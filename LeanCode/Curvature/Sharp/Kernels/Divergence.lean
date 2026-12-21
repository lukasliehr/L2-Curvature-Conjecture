import Curvature.Sharp.Kernels.Inverse

/-!
# Pointwise divergence identity on a positive band

Contract the derivative symbols on the band. The integral
representation then upgrades this frequency identity to an
everywhere equality of the indicated smooth representatives.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]

namespace Kernels

abbrev Row := EuclideanSpace ℂ (Fin 2)

def trace : Gradient 2 Row →L[ℂ] ℂ :=
  ∑ i : Fin 2, (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 => ℂ) i).comp
    (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 => Row) i)

theorem trace_apply (A : Gradient 2 Row) : trace A = ∑ i, A i i := by
  rw [trace,sum_apply]
  rfl

theorem trace_symbol {u : L2Class 2 ℂ} (h : Localized N j u) (hj : 0 < j) :
    ∀ᵐ ξ ∂volume,
      trace ((𝓕 (bandGradient N j Row (inverseDeriv N j u)) : L2Class 2 (Gradient 2 Row)) ξ) =
        (scale j : ℂ) * (𝓕 u : L2Class 2 ℂ) ξ := by
  let v := inverseDeriv N j u
  filter_upwards [h,(inverseSymbol N j).frequency u,(gradientSymbol N j).frequency v] with ξ hξ hv hg
  change trace ((𝓕 ((gradientSymbol N j).operator v) : L2Class 2 (Gradient 2 Row)) ξ) = _
  change (𝓕 v : L2Class 2 Row) ξ = _ at hv
  rw [hg,hv,trace_apply]
  by_cases hm : ξ ∈ band N j
  · rw [← inverseValue_sum hj hm,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (gradientSymbol N j).value ξ i * ((inverseSymbol N j).value ξ i *
      (𝓕 u : L2Class 2 ℂ) ξ) = _
    simp only [gradientSymbol,inverseSymbol,if_pos hj,indicator_of_mem hm,mul_assoc]
  · simp [VectorSymbol.product,hξ hm]

end Kernels

theorem Localized.divergence {u : L2Class 2 ℂ} (h : Localized N j u) (hj : 0 < j) (x : X) :
    (∑ i, fderiv ℝ (rep (inverseDeriv N j u)) x (axis i) i) = (scale j : ℂ) * rep u x := by
  let v := inverseDeriv N j u
  let w := bandGradient N j Kernels.Row v
  have hw : Localized N j w := localized_bandGradient N j v
  change (∑ i, classicalGradient (rep v) x i i) = _
  rw [← Kernels.trace_apply,(localized_inverseDeriv N j u).gradient_point,
    rep_integral,rep_integral,← Kernels.trace.integral_comp_comm
      (Sobolev.integrable_kernel_smul hw.integrable _ _),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Kernels.trace_symbol h hj] with ξ hξ
  rw [map_smul,hξ,smul_eq_mul,smul_eq_mul,mul_left_comm]

end Curvature.Sharp
