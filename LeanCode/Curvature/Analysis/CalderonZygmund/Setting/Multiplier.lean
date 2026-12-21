import Curvature.Sobolev.Hs
import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Sobolev.IntegralPlancherel
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Bounded scalar multipliers on Euclidean L²

Definition 11.11 (`st:cz-a:setting`). Multiplication on Fourier
classes uses the bounded Borel symbol. Equality almost everywhere
suffices for equality of the resulting operators.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

abbrev X := Domain 3
abbrev L2 := L2Class 3 ℂ

structure Symbol where
  val : X → ℂ
  measurable : Measurable val
  bound : ℝ
  le : ∀ x, ‖val x‖ ≤ bound

namespace Symbol

variable (a : Symbol)

theorem nonneg : 0 ≤ a.bound := (norm_nonneg _).trans (a.le 0)

theorem mem : MemLp a.val ⊤ volume :=
  memLp_top_of_bound a.measurable.aestronglyMeasurable a.bound (.of_forall a.le)

def multiply : L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (a.mem.toLp a.val)

theorem multiply_ae (F : L2) : ⇑(a.multiply F) =ᵐ[volume] fun ξ => a.val ξ * F ξ := by
  have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (a.mem.toLp a.val) F
  filter_upwards [he,a.mem.coeFn_toLp] with ξ hξ ha
  exact hξ.trans (by rw [ha]; rfl)

def op : L2 →L[ℂ] L2 :=
  let U := (Lp.fourierTransformₗᵢ X ℂ).toContinuousLinearEquiv
  U.symm.toContinuousLinearMap ∘L a.multiply ∘L U.toContinuousLinearMap

theorem op_eq (f : L2) : a.op f = 𝓕⁻ (a.multiply (𝓕 f)) := rfl

theorem fourier_op (f : L2) :
    (𝓕 (a.op f) : L2) =ᵐ[volume] fun ξ => a.val ξ * (𝓕 f : L2) ξ := by
  rw [op_eq,fourier_fourierInv_eq]
  exact a.multiply_ae _

theorem op_ext {b : Symbol} (he : a.val =ᵐ[volume] b.val) : a.op = b.op := by
  apply ContinuousLinearMap.ext
  intro f
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 (a.op f) = 𝓕 (b.op f)
  apply Lp.ext
  filter_upwards [a.fourier_op f,b.fourier_op f,he] with ξ ha hb h
  rw [ha,hb,h]

theorem norm_le (f : L2) : ‖a.op f‖ ≤ a.bound * ‖f‖ := by
  rw [← Lp.norm_fourier_eq (a.op f),← Lp.norm_fourier_eq f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [a.fourier_op f] with ξ h
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right (a.le ξ) (norm_nonneg _)

theorem op_norm_le : ‖a.op‖ ≤ a.bound :=
  ContinuousLinearMap.opNorm_le_bound _ a.nonneg a.norm_le

theorem norm_eq (ha : ∀ᵐ x ∂volume, ‖a.val x‖ = 1) (f : L2) : ‖a.op f‖ = ‖f‖ := by
  rw [← Lp.norm_fourier_eq (a.op f),← Lp.norm_fourier_eq f]
  have he : ∀ᵐ x ∂volume, ‖(𝓕 (a.op f) : L2) x‖ = ‖(𝓕 f : L2) x‖ := by
    filter_upwards [a.fourier_op f,ha] with ξ h hξ
    rw [h,norm_mul,hξ,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

theorem pairing_formula (f g : L2) :
    pairing ℂ (a.op f) g = ∫ ξ, a.val ξ * (𝓕 f : L2) ξ * conj ((𝓕 g : L2) ξ) := by
  rw [pairing,← Lp.inner_fourier_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.fourier_op f] with ξ h
  rw [RCLike.inner_apply,h]

theorem symmetric (ha : ∀ x, star (a.val x) = a.val x) (f g : L2) :
    pairing ℂ (a.op f) g = pairing ℂ f (a.op g) := by
  rw [a.pairing_formula,pairing,← Lp.inner_fourier_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.fourier_op g] with ξ h
  rw [RCLike.inner_apply,h,map_mul,show conj (a.val ξ) = a.val ξ from ha ξ]
  ring

theorem selfAdjoint (ha : ∀ x, star (a.val x) = a.val x) : IsSelfAdjoint a.op :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => (a.symmetric ha y x).symm

end Symbol
end Curvature.Elliptic.CZ
