import Curvature.Heat.Scale.Minimum
import Curvature.Heat.Scale.Integral.Basic

/-!
# Resolvent integrals on compact parameter intervals

For Lemma 49.3(2), exchange the continuous symbol integral with
the bounded calculus and the Hilbert space pairing only on each
compact interval. Pass to the full extended cost by monotonicity.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology ComplexOrder InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {a b s t : ℝ}

def D (s : ℝ) (x : H) (n : ℕ) := (⟪x,hR.calculus (k s n) x⟫_ℂ).re

theorem D_nonneg (s : ℝ) (x : H) (n : ℕ) : 0 ≤ D hR s x n :=
  (Complex.nonneg_iff.mp (hR.inner_calculus_nonneg (k_nonneg s n) x)).1

theorem D_mono (s : ℝ) (x : H) : Monotone (D hR s x) := by
  intro n m h
  exact (Complex.le_def.mp (hR.inner_calculus_mono (k_mono s h) x)).1

theorem integrand_residual (s : ℝ) (ht : 0 < t) :
    integrand s t = (t⁻¹ * (t ^ (-s))^2) • residual ht := by
  ext y
  rw [integrand_apply s ht,ContinuousMap.smul_apply,smul_eq_mul,residual_apply]
  have he : t ^ (1-2*s) = t * (t ^ (-s))^2 := by
    rw [show 1-2*s = 1+(-s+-s) by ring,Real.rpow_add ht,Real.rpow_one,Real.rpow_add ht,sq]
  rw [he]
  have hd := add_pos_of_nonneg_of_pos y.property.1 (sq_pos_of_pos ht)
  field_simp

include hi
theorem integrand_pairing (s : ℝ) (ht : 0 < t) (x : H) :
    ENNReal.ofReal (⟪x,hR.calculus (integrand s t) x⟫_ℂ).re =
      ENNReal.ofReal t⁻¹ * (pair hR hi).weighted s x t ^ 2 := by
  have hn := (pair hR hi).K_nonneg t (mem_total hR hi x)
  rw [integrand_residual s ht,map_smul,smul_apply]
  change ENNReal.ofReal (⟪x,((↑(t⁻¹ * (t ^ (-s))^2) : ℂ) • hR.calculus (residual ht) x)⟫_ℂ).re = _
  rw [inner_smul_right,K_pairing hR hi ht,← Complex.ofReal_mul,Complex.ofReal_re,
    Interpolation.Pair.weighted,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul
      (by positivity),ENNReal.ofReal_pow hn,ENNReal.ofReal_pow (by positivity),mul_pow,mul_assoc]

theorem cut_cost (s : ℝ) (x : H) (n : ℕ) :
    (∫⁻ t in cut n, ENNReal.ofReal t⁻¹ * (pair hR hi).weighted s x t ^ 2) =
      ENNReal.ofReal (D hR s x n) := by
  obtain ⟨hu,he⟩ := (hR.integral_calculus (integrable_integrand s n)).2.2.2 x x
  have hp : 0 ≤ᵐ[volume.restrict (cut n)]
      (fun t => (⟪x,hR.calculus (integrand s t) x⟫_ℂ).re) := by
    filter_upwards [ae_restrict_mem (cut_measurable n)] with t ht
    exact (Complex.nonneg_iff.mp (hR.inner_calculus_nonneg
      (fun y => integrand_nonneg s (cut_pos n ht) y) x)).1
  rw [D,k,← he]
  refine Eq.trans ?_ (congrArg ENNReal.ofReal (integral_re hu))
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal hu.re hp).symm
  exact lintegral_congr_ae ((ae_restrict_mem (cut_measurable n)).mono fun _ ht =>
    (integrand_pairing hR hi s (cut_pos n ht) x).symm)

theorem size_iSup (s : ℝ) (x : H) :
    (pair hR hi).size s x ^ 2 = ⨆ n, ENNReal.ofReal (D hR s x n) := by
  rw [Interpolation.Pair.size_sq _ _ (mem_total hR hi x),← iUnion_cut,
    setLIntegral_iUnion_of_directed _ cut_mono.directed_le]
  exact iSup_congr (cut_cost hR hi s x)

theorem cost_limit (s : ℝ) (x : H) :
    Tendsto (fun n => ENNReal.ofReal (D hR s x n)) atTop (𝓝 ((pair hR hi).size s x ^ 2)) := by
  rw [size_iSup]
  exact tendsto_atTop_iSup (ENNReal.ofReal_mono.comp (D_mono hR s x))

end Curvature.Heat.Scale
