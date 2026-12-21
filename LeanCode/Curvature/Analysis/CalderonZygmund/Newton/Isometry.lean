import Curvature.Analysis.CalderonZygmund.Setting.Hessian
import Curvature.Analysis.CalderonZygmund.Setting.Symbols
import Curvature.Sobolev.Gradient

/-!
# The scalar-input Hessian isometry on L²

For Proposition 11.17 (`sc:cz:newton`), part (d), the pointwise sum
of squares of the nine symbols is one off the null singleton. Using
the integral of the square of the array norm preserves constant one.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

theorem m_square {ξ : X} (hξ : ξ ≠ 0) : ∑ i, ∑ j, m i j ξ ^ 2 = 1 := by
  have he : ∑ i, ξ i ^ 2 = ‖ξ‖^2 := (EuclideanSpace.real_norm_sq_eq ξ).symm
  simp only [m,div_pow,mul_pow,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,he]
  rw [← sq,div_self (by positivity)]

theorem norm_sum_T (f : L2) : ∑ k : Fin 3 × Fin 3, ‖T k.1 k.2 f‖ ^ 2 = ‖f‖ ^ 2 := by
  let W (k : Fin 3 × Fin 3) : L2 := 𝓕 (T k.1 k.2 f)
  have he (k : Fin 3 × Fin 3) : ‖T k.1 k.2 f‖ ^ 2 =
      ∫ x, ‖W k x‖ ^ 2 := (congrArg (· ^ 2) (Lp.norm_fourier_eq _)).symm.trans (Sobolev.l2_norm_sq _)
  simp_rw [he]
  rw [← integral_finsetSum _ (fun k _ => Sobolev.l2_sq_integrable (W k)),
    ← Lp.norm_fourier_eq f,Sobolev.l2_norm_sq]
  apply integral_congr_ae
  have hn : ∀ᵐ ξ : X ∂volume, ξ ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0:X))
  filter_upwards [hn,ae_all_iff.mpr (fun i => ae_all_iff.mpr
    (fun j => fourier_T i j f))] with ξ hξ h
  simp only [W,h,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    ← Finset.sum_mul,Fintype.sum_prod_type,m_square hξ,one_mul]

theorem T_mem (f : L2) : MemLp (pack (fun i j => T i j f)) 2 volume :=
  memLp_piLp_iff.mpr fun k => Lp.memLp (T k.1 k.2 f)

theorem T_array_norm (f : L2) :
    ‖(T_mem f).toLp _‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.l2_norm_sq,← norm_sum_T]
  simp_rw [Sobolev.l2_norm_sq]
  rw [← integral_finsetSum _ (fun k _ => Sobolev.l2_sq_integrable (T k.1 k.2 f))]
  apply integral_congr_ae
  filter_upwards [(T_mem f).coeFn_toLp] with x hx
  rw [hx,PiLp.norm_sq_eq_of_L2]
  rfl

theorem T_array_isometry (f : L2) :
    eLpNorm (pack (fun i j => T i j f)) 2 volume = ‖f‖ₑ := by
  simpa only [ofReal_norm,Lp.enorm_toLp] using congrArg ENNReal.ofReal (T_array_norm f)

end Curvature.Elliptic.CZ
