import Curvature.Showcase.Statement

/-!
# The squared length of the showcase as a contraction of the library

`normSq h T` contracts all slots of `T` with the inverse of the matrix `h`. If `h` is the matrix of
a bilinear form in a basis and `T` has the components of a multilinear form or of a covariant
tensor, this is the contraction of the library with that form. The forms used are the metric of a
slice and the positive definite form `g + 2 T♭ ⊗ T♭` of an observer `T`.
-/

open Module
open scoped Manifold

noncomputable section

namespace Curvature.Showcase

section Algebra

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V] {r : ℕ}

/-- The components of a multilinear form, for any bilinear form `B`. -/
theorem normSq_eq_contract (b : Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V) {h : Matrix ι ι ℝ}
    (hh : ∀ i j, h i j = B (b i) (b j)) (A : MultilinearMap ℝ (fun _ : Fin r => V) ℝ) :
    normSq h (fun a => A (b ∘ a)) = Observer.contract B b A A := by
  have he : h = LinearMap.BilinForm.toMatrix b B := by
    ext i j
    rw [hh, LinearMap.BilinForm.toMatrix_apply]
  rw [normSq, Observer.contract, ← he]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_assoc, mul_comm]
  rfl

/-- The components of a covariant tensor, for a symmetric form given by its lowering map `L`. -/
theorem normSq_eq_metricPair (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (hs : ∀ u v, L u v = L v u) {h : Matrix ι ι ℝ} (hh : ∀ i j, h i j = L (b i) (b j))
    (F : Tensor V 0 r) : normSq h (fun a => Tensor.components b 0 r F (Fin.elim0, a)) =
      Tensor.metricPair L 0 r F F := by
  have he : h = Matrix.of fun i j => L (b i) (b j) := Matrix.ext hh
  rw [Tensor.metricPair_components b L hs, normSq, he]
  simp only [Tensor.Index, Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0,
    Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

end Algebra

section Manifold

variable {ι E H M : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M} {r : ℕ}

/-- The squared length of a covariant tensor on a Riemannian manifold. -/
theorem normSq_eq_tensorNorm (hg : IsRiemannian I g) (b : Basis ι ℝ (TangentSpace I p))
    {h : Matrix ι ι ℝ} (hh : ∀ i j, h i j = g p (b i) (b j)) (F : Tensor (TangentSpace I p) 0 r) :
    normSq h (fun a => Tensor.components b 0 r F (Fin.elim0, a)) = hg.tensorNorm F ^ 2 := by
  have hn : 0 ≤ Tensor.metricPair (hg.flat p) 0 r F F := by
    by_cases hF : F = 0
    · simp [hF]
    · exact (hg.tensorPair_positive hF).le
  rw [normSq_eq_metricPair b (hg.flat p) (hg.symm p) hh, IsRiemannian.tensorNorm, Tensor.metricNorm,
    Real.sq_sqrt hn]

/-- The squared length of a covariant tensor for the form `g + 2 T♭ ⊗ T♭` of an observer `T`. -/
theorem normSq_eq_observerSquared (hg : IsLorentzian I g) {T : TangentSpace I p}
    (ht : g p T T = -1) (b : Basis ι ℝ (TangentSpace I p)) {h : Matrix ι ι ℝ}
    (hh : ∀ i j, h i j = g p (b i) (b j) + 2 * g p (b i) T * g p (b j) T)
    (F : Tensor (TangentSpace I p) 0 r) :
    normSq h (fun a => Tensor.components b 0 r F (Fin.elim0, a)) = hg.observerSquared ht F :=
  normSq_eq_metricPair b (hg.observerFlat ht) (hg.observerFlat_symm ht)
    (fun i j => (hh i j).trans (hg.observerFlat_apply ht _ _).symm) F

/-- The squared observer length of the curvature jets, from their values on a basis. -/
theorem normSq_eq_observerSq (hg : SmoothMetric I g) (T : TangentSpace I p) (j : ℕ)
    (b : Basis ι ℝ (TangentSpace I p)) {h : Matrix ι ι ℝ}
    (hh : ∀ i j, h i j = g p (b i) (b j) + 2 * g p (b i) T * g p (b j) T) :
    normSq h (fun a => hg.jet j p (b ∘ a)) = hg.observerSq j T b :=
  normSq_eq_contract b (Observer.form (g p).toBilinForm T)
    (fun i j => by rw [hh, Observer.form_apply]; rfl) (hg.jet j p).toMultilinearMap

end Manifold

end Curvature.Showcase
