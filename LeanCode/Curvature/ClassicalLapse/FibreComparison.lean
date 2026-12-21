import Curvature.Weighted.Elliptic.Comparison.Basis
import Curvature.Tensor.Vector.Pairing
import Curvature.Green.Comparison.Basic

/-!
# Comparing covariant tensor norms in dimension three

Part 20, `st:fd207-2:fibre-comparison`. A frame orthonormal for the
first metric identifies its full contraction with an ordinary
Euclidean square sum. Diagonalizing the second metric in that frame
contributes one inverse eigenvalue per covariant slot.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.ClassicalLapse
open Tensor
open Harmonic (X)

namespace FibreComparison

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {h g : V ≃ₗ[ℝ] Dual ℝ V} {C : ℝ} {r : ℕ}

local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem coordinates (hd : finrank ℝ V = 3) (hs : ∀ u v, h u v = h v u)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) :
    ∃ P : X ≃ₗ[ℝ] V, ∀ v, h (P v) (P v) = ‖v‖^2 := by
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := h.toLinearMap) hs hp hd
  let P := (e).toBasis.equiv b (Equiv.refl _)
  have he (i : Fin 3) : P ((e) i) = b i := (e).toBasis.equiv_apply i b (Equiv.refl _)
  have ht : LinearMap.BilinForm.comp h.toLinearMap P.toLinearMap P.toLinearMap = innerₗ X := by
    refine (e).toBasis.ext fun i => (e).toBasis.ext fun j => ?_
    change h (P ((e) i)) (P ((e) j)) = ⟪(e) i,(e) j⟫
    rw [he,he,(e).inner_eq_ite]
    exact hb i j
  refine ⟨P,fun v => ?_⟩
  change LinearMap.BilinForm.comp h.toLinearMap P.toLinearMap P.toLinearMap v v = _
  rw [ht]
  exact real_inner_self_eq_norm_sq v

theorem squared (hd : finrank ℝ V = 3) (hs : ∀ u v, h u v = h v u)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (gs : ∀ u v, g u v = g v u) (hC : 1 ≤ C)
    (hc : ∀ v, C⁻¹ * h v v ≤ g v v ∧ g v v ≤ C * h v v) (T : Tensor V 0 r) :
    C⁻¹ ^ r * metricPair h 0 r T T ≤ metricPair g 0 r T T ∧
      metricPair g 0 r T T ≤ C ^ r * metricPair h 0 r T T := by
  obtain ⟨P,hP⟩ := coordinates hd hs hp
  have hc' (v : X) : C⁻¹ * ‖v‖^2 ≤ g (P v) (P v) ∧ g (P v) (P v) ≤ C * ‖v‖^2 := by
    rw [← hP]
    exact hc _
  have hp' := zero_lt_one.trans_le hC
  have hh (v : X) : 1 * ‖v‖^2 ≤ h (P v) (P v) ∧ h (P v) (P v) ≤ 1 * ‖v‖^2 := by
    simp [hP]
  have h₁ := Weighted.Elliptic.Comparison.compare_sq P hs zero_lt_one le_rfl hh T
  have h₂ := Weighted.Elliptic.Comparison.compare_sq P gs (inv_pos.mpr hp')
    ((inv_le_one_of_one_le₀ hC).trans hC) hc' T
  simp only [inv_one,one_pow,one_mul] at h₁
  rw [le_antisymm h₁.2 h₁.1]
  simpa only [pow_zero,one_mul,inv_inv] using h₂

theorem dual (hd : finrank ℝ V = 3) (hs : ∀ u v, h u v = h v u)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (gs : ∀ u v, g u v = g v u) (hC : 1 ≤ C)
    (hc : ∀ v, C⁻¹ * h v v ≤ g v v ∧ g v v ≤ C * h v v) (α : Dual ℝ V) :
    C⁻¹ * α (h.symm α) ≤ α (g.symm α) ∧ α (g.symm α) ≤ C * α (h.symm α) := by
  simpa only [metricPair_oneForm,LinearEquiv.apply_symm_apply,pow_one] using
    squared hd hs hp gs hC hc ((oneFormEquiv V).symm α)

/-- This includes the scalar case r = 0. -/
theorem tensor (hd : finrank ℝ V = 3) (hs : ∀ u v, h u v = h v u)
    (hp : ∀ v, v ≠ 0 → 0 < h v v) (gs : ∀ u v, g u v = g v u) (hC : 1 ≤ C)
    (hc : ∀ v, C⁻¹ * h v v ≤ g v v ∧ g v v ≤ C * h v v) (T : Tensor V 0 r) :
    C ^ (-((r:ℝ)/2)) * metricNorm h T ≤ metricNorm g T ∧
      metricNorm g T ≤ C ^ ((r:ℝ)/2) * metricNorm h T := by
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨hl,hu⟩ := squared hd hs hp gs hC hc T
  have hsqrt : (√C)^r = √(C ^ r) := by
    conv_lhs => rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg C) r),pow_right_comm,
      Real.sq_sqrt hC'.le]
  rw [Real.rpow_neg hC'.le,Real.rpow_div_two_eq_sqrt _ hC'.le,Real.rpow_natCast,
    hsqrt,← Real.sqrt_inv,← inv_pow,metricNorm,metricNorm,
    ← Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hC'.le) _),← Real.sqrt_mul (pow_nonneg hC'.le _)]
  exact ⟨Real.sqrt_le_sqrt hl,Real.sqrt_le_sqrt hu⟩

end FibreComparison

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {h g : BilinearField I M} {p : M} {C : ℝ} {r : ℕ}
    (hh : IsRiemannian I h) (hg : IsRiemannian I g)
    (hC : 1 ≤ C) (hc : ∀ v, C⁻¹ * h p v v ≤ g p v v ∧ g p v v ≤ C * h p v v)

include hh hg hC hc

theorem covector_comparison (α : Dual ℝ (TangentSpace I p)) :
    C⁻¹ * α ((hh.flat p).symm α) ≤ α ((hg.flat p).symm α) ∧
      α ((hg.flat p).symm α) ≤ C * α ((hh.flat p).symm α) := by
  letI := tangent_finite I p
  exact FibreComparison.dual (h := hh.flat p) (g := hg.flat p)
    ((tangent_finrank p).trans (by simp [X])) (hh.symm p) (hh.positive p) (hg.symm p) hC hc α

theorem tensor_comparison (T : Tensor (TangentSpace I p) 0 r) :
    C ^ (-((r:ℝ)/2)) * hh.tensorNorm T ≤ hg.tensorNorm T ∧
    hg.tensorNorm T ≤ C ^ ((r:ℝ)/2) * hh.tensorNorm T := by
  letI := tangent_finite I p
  exact FibreComparison.tensor (h := hh.flat p) (g := hg.flat p)
    ((tangent_finrank p).trans (by simp [X])) (hh.symm p) (hh.positive p) (hg.symm p) hC hc T

end Curvature.ClassicalLapse
