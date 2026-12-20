import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Jacobian of the cone over a sphere chart

Part 1, Lemma 4.15 (`st:fm004-1:polar-measure`). Differentiating the squared
norm annihilates the cross terms between the radial column and the tangent
columns. The determinant of the resulting Gram matrix gives the surface
density, independently of any orientation choices.
-/

open Metric Set
open scoped InnerProductSpace Topology

noncomputable section

namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The square root of the Gram determinant of the derivative columns. -/
def surfaceJacobian (D : EuclideanSpace ℝ (Fin n) →L[ℝ] E) : ℝ :=
  Real.sqrt (Matrix.gram ℝ (fun i ↦ D (EuclideanSpace.basisFun (Fin n) ℝ i))).det

theorem continuous_surfaceJacobian :
    Continuous (surfaceJacobian : (EuclideanSpace ℝ (Fin n) →L[ℝ] E) → ℝ) := by
  unfold surfaceJacobian
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.gram_apply]
  fun_prop

/-- The derivative of a sphere parametrization is tangential at every
point where the ambient derivative exists. -/
theorem sphere_deriv_orthogonal {u : EuclideanSpace ℝ (Fin n) → sphere (0 : E) 1}
    {x : EuclideanSpace ℝ (Fin n)} {D : EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    (hu : HasFDerivAt (fun y ↦ (u y : E)) D x) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪(u x : E), D w⟫_ℝ = 0 := by
  have h := (hasStrictFDerivAt_norm_sq (u x : E)).hasFDerivAt.comp x hu
  have hconst : (fun _ ↦ (1 : ℝ)) =ᶠ[𝓝 x]
      (fun z : E ↦ ‖z‖ ^ 2) ∘ (fun y ↦ (u y : E)) :=
    .of_forall fun y ↦ by simp [norm_eq_of_mem_sphere]
  have he := (h.congr_of_eventuallyEq hconst).unique (hasFDerivAt_const (1 : ℝ) x)
  have hew := DFunLike.congr_fun he w
  simp [two_smul] at hew
  linarith

variable [FiniteDimensional ℝ E]

/-- An endomorphism with one radial column and the scaled tangent columns
has absolute determinant `r ^ n` times the surface density. -/
theorem abs_det_radial_columns (L : E →L[ℝ] E) (D : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (b : OrthonormalBasis (Fin 1 ⊕ Fin n) ℝ E) {v : E} (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) (htan : ∀ w, ⟪v, D w⟫_ℝ = 0)
    (hleft : ∀ i, L (b (.inl i)) = v)
    (hright : ∀ j, L (b (.inr j)) = r • D (EuclideanSpace.basisFun (Fin n) ℝ j)) :
    |L.det| = r ^ n * surfaceJacobian D := by
  let G := Matrix.gram ℝ (fun i ↦ D (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hg : Matrix.gram ℝ (fun i ↦ L (b i)) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (r ^ 2 • G) := by
    ext (i | i) (j | j)
    · simp [hleft, hv, Subsingleton.elim i j]
    · simp [hleft, hright, inner_smul_right, htan]
    · have htan' (w) : ⟪D w, v⟫_ℝ = 0 := by rw [real_inner_comm, htan]
      simp [hleft, hright, real_inner_smul_left, htan']
    · simp [G, hright, real_inner_smul_left, inner_smul_right, sq, mul_assoc]
  have hdet := L.toLinearMap.normDet_sq_eq_det_gram b
  rw [LinearMap.normDet_eq_abs_det] at hdet
  change |L.det| ^ 2 = (Matrix.gram ℝ (fun i ↦ L (b i))).det at hdet
  rw [hg, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul,
    Fintype.card_fin, ← pow_mul, mul_comm 2 n, pow_mul] at hdet
  rw [← Real.sqrt_sq (abs_nonneg L.det), hdet, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg hr n)]
  rfl

/-- The polar derivative in any orthogonal splitting into radius and parameters.
The result is applied at positive radii, and also holds at radius zero. -/
theorem abs_det_fderiv_cone
    (e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → sphere (0 : E) 1}
    (z : E) (hr : 0 ≤ (e z).ofLp.1)
    (hu : DifferentiableAt ℝ (fun y ↦ (u y : E)) (e z).ofLp.2) :
    |(fderiv ℝ (fun w : E ↦ (e w).ofLp.1 • (u (e w).ofLp.2 : E)) z).det| =
      (e z).ofLp.1 ^ n *
        surfaceJacobian (fderiv ℝ (fun y ↦ (u y : E)) (e z).ofLp.2) := by
  let c := e.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hc : HasFDerivAt (fun w ↦ (e w).ofLp) c.toContinuousLinearMap z := c.hasFDerivAt
  have hd := hc.fst.smul (hu.hasFDerivAt.comp z hc.snd)
  let b := ((OrthonormalBasis.singleton (Fin 1) ℝ).prod
    (EuclideanSpace.basisFun (Fin n) ℝ)).map e.symm
  have hD : fderiv ℝ (fun w : E ↦ (e w).ofLp.1 • (u (e w).ofLp.2 : E)) z = _ := hd.fderiv
  rw [hD]
  apply abs_det_radial_columns _ _ b (norm_eq_of_mem_sphere (u (e z).ofLp.2)) hr
    (sphere_deriv_orthogonal hu.hasFDerivAt)
  · intro i
    unfold b
    erw [OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply]
    simp [c]
  · intro j
    unfold b
    erw [OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply]
    simp [c]

end Curvature
