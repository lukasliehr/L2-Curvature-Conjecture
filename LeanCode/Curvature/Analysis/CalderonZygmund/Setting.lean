import Curvature.Analysis.CalderonZygmund.Setting.Hessian
import Curvature.Analysis.CalderonZygmund.Setting.Symbols
import Curvature.Elliptic.CZBackground
import Curvature.Sobolev.ComplexTests

/-!
# Euclidean conventions, multiplier operators and Newtonian kernels

Part 3, Definition 11.11 (`st:cz-a:setting`). We use Borel volume,
`Lp` and the Euclidean pointwise norm, with Borel representatives
supplied by the completion results of `CZBackground`. The real inclusion
below acts componentwise in the given coordinates. The Fourier operators
are the unitary transforms of `Sobolev.plancherel`, with pointwise
representatives for integrable inputs by `Sobolev.integral_plancherel`.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

section Arrays

variable {ι : Type*} [Fintype ι]

def realArray : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 fun i => (x i : ℂ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]
  norm_map' x := by simp [PiLp.norm_eq_of_L2]

@[simp] theorem realArray_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    realArray x i = (x i : ℂ) := rfl

theorem realArray_norm {Y : Type*} [MeasurableSpace Y]
    (f : Y → EuclideanSpace ℝ ι) (p : ℝ≥0∞) (μ : Measure Y) :
    eLpNorm (realArray ∘ f) p μ = eLpNorm f p μ := by
  rw [← eLpNorm_norm,← eLpNorm_norm f]
  simp only [Function.comp_apply,LinearIsometry.norm_map]

theorem realArray_weak {d : ℕ} {U : TopologicalSpace.Opens (Domain d)}
    {A : List (Domain d)} {f g : Domain d → EuclideanSpace ℝ ι}
    (h : Sobolev.HasWeakDeriv volume U A f g) :
    Sobolev.HasWeakDeriv volume U A (realArray ∘ f) (realArray ∘ g) :=
  h.postcomp realArray.toContinuousLinearMap

end Arrays

section Convolution

variable {𝕜 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SMul 𝕜 E]
    (L : X → 𝕜) (f : X → E) (x : X)

def convolve : E := ∫ y, L y • f (x-y)

theorem convolve_swap : convolve L f x = ∫ y, L (x-y) • f y := by
  have h := integral_sub_left_eq_self (fun y => L y • f (x-y)) volume x
  simpa only [convolve,sub_sub_cancel] using h.symm

omit [NormedSpace ℝ E] in
theorem integrable_swap :
    Integrable (fun y => L y • f (x-y)) ↔ Integrable (fun y => L (x-y) • f y) := by
  rw [← integrable_comp_sub_left (fun y => L y • f (x-y)) x]
  simp only [sub_sub_cancel]

end Convolution

def N (x : X) := -1 / (4 * π * ‖x‖)

def K (i j : Fin 3) (x : X) :=
  ((if i = j then 1 else 0) * ‖x‖^2 - 3*x i*x j) / (4 * π * ‖x‖^5)

@[simp] theorem N_zero : N 0 = 0 := by simp [N]
@[simp] theorem K_zero (i j : Fin 3) : K i j 0 = 0 := by simp [K]

theorem N_measurable : Measurable N := by unfold N; fun_prop

theorem K_measurable (i j : Fin 3) : Measurable (K i j) := by
  have hi : Measurable (fun x : X => x i) := (EuclideanSpace.proj i).continuous.measurable
  have hj : Measurable (fun x : X => x j) := (EuclideanSpace.proj j).continuous.measurable
  unfold K
  fun_prop

end Curvature.Elliptic.CZ
