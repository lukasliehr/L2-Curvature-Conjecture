import Curvature.Optical.Massive.Rows.Column
import Curvature.Optical.Massive.Flat.Derivative

/-!
# The two signed flat symbols

The Clifford relations give the exact norm and inverse at every
frequency, including the origin. No choice of basis of the block
space is used.
-/

open Filter MeasureTheory
open scoped ENNReal Real InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.Massive.Flat

open Sharp (X)
open Sharp.Euclidean (waveNumber)
open Sobolev (weight weight_sq weight_pos)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    (D : Block W)

def M (ξ : X) : W →L[ℂ] W := (2 * π * Complex.I) • D.symbol ξ

def shifted (l : ℝ) (ξ : X) : W →L[ℂ] W :=
  M D ξ + (Complex.I * l) • ContinuousLinearMap.id ℂ W

theorem M_rows (ξ : X) (v : W) :
    M D ξ v = ∑ i, D.row i (waveNumber i ξ • v) := by
  rw [M, smul_apply, D.symbol_apply, D.expand, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Block.insert_apply, waveNumber, (D.row i).map_smul_of_tower,
    ← IsScalarTower.algebraMap_smul ℂ (ξ i), map_smul, mul_smul (2 * π * Complex.I : ℂ)]
  rfl

theorem shifted_apply (l : ℝ) (ξ : X) (v : W) :
    shifted D l ξ v = M D ξ v + (Complex.I * l) • v := rfl

theorem shifted_measurable (l : ℝ) {v : X → W} (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (fun ξ => shifted D l ξ (v ξ)) volume := by
  simp_rw [shifted_apply, M_rows, Fin.sum_univ_two]
  have h (i : Fin 2) : Continuous (waveNumber i) := by unfold waveNumber; fun_prop
  exact (((D.row 0).continuous.comp_aestronglyMeasurable
      ((h 0).aestronglyMeasurable.smul hv)).add
    ((D.row 1).continuous.comp_aestronglyMeasurable
      ((h 1).aestronglyMeasurable.smul hv))).add
        (aestronglyMeasurable_const.smul hv)

variable {D} (h : D.Clifford)
include h

theorem M_pair (ξ : X) (v w : W) : ⟪M D ξ v, w⟫_ℂ = ⟪v, M D ξ w⟫_ℂ := by
  simp only [M, smul_apply, inner_smul_left, inner_smul_right,
    h.skew, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem M_adjoint [CompleteSpace W] (ξ : X) : (M D ξ).adjoint = M D ξ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, M_pair h]

theorem M_square (ξ : X) (v : W) :
    M D ξ (M D ξ v) = (4 * π^2 * ‖ξ‖^2) • v := by
  simp only [M, smul_apply, map_smul, h.square]
  rw [← IsScalarTower.algebraMap_smul ℂ (-(‖ξ‖ ^ 2)) v,
    ← IsScalarTower.algebraMap_smul ℂ (4 * π ^ 2 * ‖ξ‖ ^ 2) v, ← mul_smul, ← mul_smul]
  congr 1
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  change ((2 * π * Complex.I : ℂ) * (2 * π * Complex.I) * -((‖ξ‖ : ℂ)^2)) =
    (4 * (π : ℂ)^2 * (‖ξ‖ : ℂ)^2)
  rw [← sq, mul_pow, Complex.I_sq]
  ring

theorem shifted_pair (l : ℝ) (ξ : X) (v w : W) :
    ⟪shifted D l ξ v, w⟫_ℂ = ⟪v, shifted D (-l) ξ w⟫_ℂ := by
  simp only [shifted_apply, inner_add_left, inner_add_right, M_pair h, inner_smul_left,
    inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

theorem shifted_mul {l : ℝ} (hl : l = 1 ∨ l = -1) (ξ : X) (v : W) :
    shifted D (-l) ξ (shifted D l ξ v) = weight ξ ^ 2 • v := by
  have he : (Complex.I * (l : ℂ)) * (Complex.I * l) = -1 := by
    rcases hl with rfl | rfl <;> simp [Complex.I_mul_I]
  rw [shifted_apply, shifted_apply, map_add, map_smul, M_square h, Complex.ofReal_neg, mul_neg,
    neg_smul, smul_add, ← mul_smul, he, neg_one_smul, weight_sq, add_smul, one_smul]
  abel

theorem shifted_norm {l : ℝ} (hl : l = 1 ∨ l = -1) (ξ : X) (v : W) :
    ‖shifted D l ξ v‖ = weight ξ * ‖v‖ := by
  have hw := weight_pos ξ
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ), shifted_pair h, shifted_mul h hl,
    ← IsScalarTower.algebraMap_smul ℂ (weight ξ ^ 2) v, inner_smul_right,
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact Complex.re_ofReal_mul _ _

end Curvature.Optical.Massive.Flat
