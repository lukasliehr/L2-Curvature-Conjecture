import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Jacobi's determinant formula and logarithmic volume derivative

Lemmas 10.6 (`st:fm010-1:det-derivative`) and 30.5 (`st:fm032-1:log-det`).
Differentiating the finite permutation sum gives one replaced column
at a time. This first identity also holds at singular matrices.
-/

open Filter Matrix
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

namespace Curvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ}
    {D : Matrix ι ι ℝ} {t : ℝ}

private def matrixEntry (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => M i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem product_updateCol (M D : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (j : ι) :
    (∏ k, M.updateCol j (fun i => D i j) (σ k) k) =
      (∏ k ∈ Finset.univ.erase j, M (σ k) k) * D (σ j) j := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Matrix.updateCol_apply, if_neg (Finset.mem_erase.mp hk).1]

/-- Column replacement formula, including a matrix of size zero. -/
theorem hasDerivAt_det_columns (h : HasDerivAt A D t) :
    HasDerivAt (fun s => (A s).det)
      (∑ j, ((A t).updateCol j (fun i => D i j)).det) t := by
  have he (i j : ι) : HasDerivAt (fun s => A s i j) (D i j) t :=
    (matrixEntry i j).hasFDerivAt.comp_hasDerivAt t h
  simp only [Matrix.det_apply', product_updateCol]
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  rw [← Finset.mul_sum]
  exact (HasDerivAt.fun_finsetProd (f := fun i s => A s (σ i) i) (f' := fun i => D (σ i) i)
    (u := Finset.univ) (fun i _ => he _ _)).const_mul _

private theorem updateCol_det (M D : Matrix ι ι ℝ) (h : M.det ≠ 0) (j : ι) :
    (M.updateCol j (fun i => D i j)).det = M.det * (M⁻¹ * D) j j := by
  have he : (fun k => D k j) = fun k => ∑ i, (M⁻¹ * D) i j • M k i := by
    funext k
    calc
      D k j = (M * (M⁻¹ * D)) k j := by
        rw [← Matrix.mul_assoc, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
      _ = _ := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he, Matrix.det_updateCol_sum M j (fun i => (M⁻¹ * D) i j), smul_eq_mul, mul_comm]

/-- **Lemma 10.6** (`st:fm010-1:det-derivative`). A representative on an
open interval has its ordinary derivative at every given interior point. -/
theorem hasDerivAt_det (h : HasDerivAt A D t) (hu : (A t).det ≠ 0) :
    HasDerivAt (fun s => (A s).det) ((A t).det * ((A t)⁻¹ * D).trace) t := by
  have hd := hasDerivAt_det_columns h
  simp only [updateCol_det _ _ hu, ← Finset.mul_sum] at hd
  exact hd

/-- **Lemma 30.5** (`st:fm032-1:log-det`), including nonvanishing on
an entire neighbourhood, for either sign of the determinant. -/
theorem hasDerivAt_log_abs_det (h : HasDerivAt A D t) (hu : (A t).det ≠ 0) :
    (∀ᶠ s in 𝓝 t, 0 < |(A s).det|) ∧
    HasDerivAt (fun s => Real.log |(A s).det|) ((A t)⁻¹ * D).trace t := by
  have hd := hasDerivAt_det h hu
  refine ⟨hd.continuousAt.abs.eventually (lt_mem_nhds (abs_pos.mpr hu)), ?_⟩
  simp only [Real.log_abs]
  simpa only [mul_div_cancel_left₀ _ hu] using hd.log hu

end Curvature
