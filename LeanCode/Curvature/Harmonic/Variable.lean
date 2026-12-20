import Curvature.Harmonic.Frozen
import Curvature.Harmonic.InteriorHessian.Contraction
import Curvature.Harmonic.LocalData

/-!
# Absorbing the variation of the inverse metric

Lemma 17.32 (`sc:harmonic:ricci-flat-smooth`), Step 2. Only the values of
the coefficient on the support of the localized Hessian are used. The
smallness hypothesis uses the Frobenius norm, before summing scalar
bounds across the metric entries.
-/

open Filter MeasureTheory Finset Set
open scoped ENNReal Real Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference
open Elliptic.DifferenceQuotient (size size_add)

variable {f : Scalar} {F : Fin 3 → Scalar} {H : Fin 3 → Fin 3 → Scalar}
    {A : Mat 3} {B : X 3 → Mat 3} {S : Set (X 3)} {Λ : ℝ}

theorem Jet₂.near_frozen (w : Jet₂ f F H) (hΛ : 0 < Λ)
    (ha : ∀ v : X 3, Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp)
    (hs : MeasurableSet S) (hz : ∀ i j x, x ∉ S → H i j x = 0)
    (hb : ∀ x ∈ S, ‖B x - A‖ ≤ (2 * Λ)⁻¹)
    (hm : MemLp (contract B H) 2 (volume.restrict S)) :
    secondSize H ≤ 6 * Λ * (eLpNorm (contract B H) 2 (volume.restrict S)).toReal := by
  let T : X 3 → Elliptic.Hessian ℝ :=
    fun x => WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => H i j x
  let L := contract (fun _ => A) H
  let R := contract B H
  let μ := (volume : Measure (X 3)).restrict S
  have ht : MemLp T 2 volume :=
    memLp_piLp_iff.mpr fun i => memLp_piLp_iff.mpr (w.second i)
  have he : size T volume ≤ Λ * size L volume := by
    apply le_of_sq_le_sq _ (mul_nonneg hΛ.le ENNReal.toReal_nonneg)
    unfold size
    rw [Elliptic.hessian_l2_sq T ht]
    exact w.frozen_sq hΛ ha
  have hsL : Function.support L ⊆ S := by
    intro x hx
    by_contra hn
    apply hx
    simp [L, contract, fun i j => hz i j x hn]
  have hl : MemLp L 2 μ := (w.contract_mem A).restrict _
  have ht' : MemLp T 2 μ := ht.restrict _
  have hdiff : ∀ᵐ x ∂μ, ‖(L-R) x‖ ≤ (2*Λ)⁻¹ * ‖T x‖ := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have hc : (L-R) x = Harmonic.InteriorHessian.contract (A - B x) (T x) := by
      simp only [L,R,T,contract, Pi.sub_apply,Harmonic.InteriorHessian.contract,
        Matrix.sub_apply, smul_eq_mul, sub_mul, sum_sub_distrib]
    rw [hc]
    exact (Harmonic.InteriorHessian.contract_bound _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).trans_le (hb x hx)) (norm_nonneg _))
  have hd : size (L-R) μ ≤ (2*Λ)⁻¹ * size T volume := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht'.2.ne)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hdiff 2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ht.2.ne
      (eLpNorm_mono_measure _ Measure.restrict_le_self)) (by positivity))
  have hu : size L volume ≤ (2*Λ)⁻¹ * size T volume + size R μ := by
    have h : size L μ ≤ size (L-R) μ + size R μ :=
      (congrArg (fun u => size u μ) (sub_add_cancel L R).symm).trans_le (size_add (hl.sub hm) hm)
    have h' : size L μ = size L volume := congrArg ENNReal.toReal
      (eLpNorm_restrict_eq_of_support_subset hsL)
    exact h'.symm.trans_le (h.trans (add_le_add hd le_rfl))
  have he' : size L volume ≤ 2 * size R μ := by
    have h := hu.trans (add_le_add (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ (2*Λ)⁻¹)) le_rfl)
    rw [show (2*Λ)⁻¹ * (Λ * size L volume) = size L volume / 2 by field_simp] at h
    linarith
  exact (w.frozen hΛ ha).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he' hΛ.le) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by
      change 3 * (Λ * (2 * size R μ)) = 6 * Λ * size R μ
      ring))

end Curvature.RicciCoordinates.Difference
