import Curvature.Harmonic.InteriorHessian.Laplacian

/-!
# Small perturbations of the trace

The contraction estimate of `sc:harmonic:interior-H2` uses only the
Frobenius distance to the identity. No derivative of the coefficients
is taken. We also isolate the two product terms with one cutoff derivative.
-/

open Filter MeasureTheory Set Finset TopologicalSpace
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.InteriorHessian

open Sobolev Extension.Ball.Density
open Sobolev.Ball (size size_nonneg)
open Elliptic.DifferenceQuotient (size_add)

variable {E : Type*} [NormedAddCommGroup E] {Ω : Opens (Domain 3)}
    {A : Matrix (Fin 3) (Fin 3) ℝ} {a : Domain 3 → Matrix (Fin 3) (Fin 3) ℝ}
    {T : Domain 3 → Hessian 3 E} {f : Domain 3 → E} {η : Domain 3 → ℝ} {x : Domain 3}

theorem matrix_bound (ha : ‖A - 1‖ ≤ 1 / 2) : ‖A‖ ≤ 3 := by
  have he : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 = 3 := by
    rw [frobenius_norm_sq]
    simp [Matrix.one_apply]
  have hi : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ 2 :=
    le_of_sq_le_sq (by rw [he]; norm_num) (by norm_num)
  exact (norm_le_insert' A 1).trans ((add_le_add hi ha).trans (by norm_num))

section Normed
variable [NormedSpace ℝ E]

/-- Contraction in the two ordered derivative slots. -/
def contract (A : Matrix (Fin 3) (Fin 3) ℝ) (T : Hessian 3 E) : E :=
  ∑ i, ∑ j, A i j • T i j

theorem contract_one (T : Hessian 3 E) : contract 1 T = ∑ i, T i i := by
  simp [contract, Matrix.one_apply, ite_smul]

theorem contract_bound (A : Matrix (Fin 3) (Fin 3) ℝ) (T : Hessian 3 E) :
    ‖contract A T‖ ≤ ‖A‖ * ‖T‖ := by
  have he : contract A T = ∑ p : Fin 3 × Fin 3, A p.1 p.2 • T p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 => A p.1 p.2 • T p.1 p.2)).symm
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  have hT : ‖T‖ ^ 2 = ∑ i, ∑ j, ‖T i j‖ ^ 2 :=
    block_sq (fun i j => T i j)
  simp only [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs, ← frobenius_norm_sq, ← hT,
    Real.sqrt_sq (norm_nonneg _)]

theorem contract_memLp {μ : Measure (Domain 3)}
    (hm : ∀ i j, AEMeasurable (fun x => a x i j) μ)
    (ha : ∀ᵐ x ∂μ, ‖a x - 1‖ ≤ 1 / 2) (ht : MemLp T 2 μ) :
    MemLp (fun x => contract (a x) (T x)) 2 μ := by
  refine ht.of_le_mul (c := 3) ?_ ?_
  · exact aestronglyMeasurable_fun_sum _ fun i _ =>
      aestronglyMeasurable_fun_sum _ fun j _ =>
        (hm i j).aestronglyMeasurable.smul ((ht.eval_piLp i).eval_piLp j).1
  · filter_upwards [ha] with x hx using (contract_bound _ _).trans
      (mul_le_mul_of_nonneg_right (matrix_bound hx) (norm_nonneg _))

private theorem product_error (hη : ContDiffAt ℝ ∞ η x) (hf : ContDiffAt ℝ ∞ f x) :
    ‖D₂ (η • f) x - η x • D₂ f x‖ ≤
      2 * ‖D₁ η x‖ * ‖D₁ f x‖ + ‖D₂ η x‖ * ‖f x‖ := by
  let B := fun i j => D₁ η x i • D₁ f x j
  let C := fun i j => D₂ η x i j • f x
  have he : D₂ (η • f) x = (η x • D₂ f x + block B) + (block (fun i j => B j i) + block C) :=
    PiLp.ext fun i => PiLp.ext fun j => H_smul hη hf (axis i) (axis j)
  have hB : ‖block B‖ = ‖D₁ η x‖ * ‖D₁ f x‖ :=
    block_product (D₁ η x).ofLp (D₁ f x).ofLp
  have hC : ‖block C‖ = ‖D₂ η x‖ * ‖f x‖ :=
    block_smul (fun i j => D₂ η x i j) (f x)
  rw [he, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans_eq ?_)
  rw [block_flip B, hB, hC]
  ring

theorem product_bound (ha : ‖A - 1‖ ≤ 1 / 2) (hη : ContDiffAt ℝ ∞ η x)
    (hf : ContDiffAt ℝ ∞ f x) (hr : η x ∈ Icc (0:ℝ) 1) :
    ‖contract A (D₂ (η • f) x)‖ ≤ ‖contract A (D₂ f x)‖ +
      6 * ‖D₁ η x‖ * ‖D₁ f x‖ + 3 * ‖D₂ η x‖ * ‖f x‖ := by
  have he : contract A (D₂ (η • f) x) - η x • contract A (D₂ f x) =
      contract A (D₂ (η • f) x - η x • D₂ f x) := by
    simp only [contract, Finset.smul_sum, ← Finset.sum_sub_distrib,
      PiLp.sub_apply, PiLp.smul_apply, smul_sub, smul_comm (η x)]
  have hη' : ‖η x‖ ≤ 1 := (Real.norm_of_nonneg hr.1).trans_le hr.2
  refine (norm_le_insert' _ (η x • contract A (D₂ f x))).trans ?_
  rw [he, norm_smul]
  refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hη')
    ((contract_bound _ _).trans (mul_le_mul (matrix_bound ha) (product_error hη hf)
      (norm_nonneg _) (by norm_num)))).trans_eq ?_
  ring

end Normed

/-- For a compactly supported field, the perturbation is absorbed with
no dependence on the domain or the target. -/
theorem compact_estimate [InnerProductSpace ℝ E]
    (hm : ∀ i j, AEMeasurable (fun x => a x i j) (volume.restrict (Ω : Set (Domain 3))))
    (ha : ∀ᵐ x ∂volume.restrict (Ω : Set (Domain 3)), ‖a x - 1‖ ≤ 1 / 2)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ Ω) :
    size Ω (D₂ f) ≤ 2 * size Ω (fun x => contract (a x) (D₂ f x)) := by
  let μ := volume.restrict (Ω : Set (Domain 3))
  let L := fun x => ∑ i, D₂ f x i i
  let F := fun x => contract (a x) (D₂ f x)
  have ht : MemLp (D₂ f) 2 μ :=
    (D₂_continuous hf).memLp_of_hasCompactSupport (D₂_compact hk)
  have hl : MemLp L 2 μ := memLp_finsetSum _ fun i _ => (ht.eval_piLp i).eval_piLp i
  have hF : MemLp F 2 μ := contract_memLp hm ha ht
  have hb : ∀ᵐ x ∂μ, ‖(L - F) x‖ ≤ 1 / 2 * ‖D₂ f x‖ := by
    filter_upwards [ha] with x hx
    have he : (L - F) x = contract (1 - a x) (D₂ f x) := by
      change (∑ i, D₂ f x i i) - contract (a x) (D₂ f x) = _
      rw [← contract_one]
      simp only [contract, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [he]
    exact (contract_bound _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_rev _ _).trans_le hx) (norm_nonneg _))
  have hd : size Ω (L - F) ≤ 1 / 2 * size Ω (D₂ f) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.2.ne)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 / 2)] at h
  have h : size Ω (D₂ f) ≤ size Ω (L - F) + size Ω F := by
    rw [hessian_eq_laplacian hf hk hs]
    exact (congrArg (size Ω) (sub_add_cancel L F).symm).trans_le (size_add (hl.sub hF) hF)
  change size Ω (D₂ f) ≤ 2 * size Ω F
  linarith

end Curvature.Harmonic.InteriorHessian
