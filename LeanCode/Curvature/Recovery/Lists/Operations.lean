import Curvature.Connection.Equations.Derivation
import Curvature.Recovery.Lists.Algebra

/-!
# Calculus of bounded lists

Lemma `st:fd171-1:list-operations` on a manifold, for sets of smooth generators. The rules for
sums, products and matrices are those of the algebra of all real functions. A smooth vector field
acts linearly and by the product rule on smooth functions, which gives the two rules for
derivatives, up to the faces. The generator sets obtained in this way consist of smooth functions.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Mat D)

section Functions

variable {M ι : Type*} [Fintype ι] {S S' : Set (M → ℝ)} {N L : ℕ} {b c : ℝ} {f g : M → ℝ}

/-- Finite linear combinations of members of classes. -/
theorem lists_linear {N : ι → ℕ} {β : ι → ℝ} {S : ι → Set (M → ℝ)} {f : ι → M → ℝ} (l : ι → ℝ)
    (h : ∀ i, f i ∈ lists (S i) (N i) (β i)) (hb : ∀ i, |l i| * β i ≤ b) :
    (fun p => ∑ i, l i * f i p) ∈ lists (⋃ i, S i) (∑ i, N i) b := by
  have he : (fun p => ∑ i, l i * f i p) = ∑ i, l i • f i := by
    funext p
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Listed.linear l h hb

/-- Products of members of two classes. -/
theorem lists_mul (hf : f ∈ lists S N b) (hg : g ∈ lists S' L c) :
    (fun p => f p * g p) ∈ lists (S * S') (N * L) (b * c) := Listed.mul hf hg

/-- Products of matrix functions. -/
theorem matrixLists_mul {V W : M → Mat} (hV : MatrixLists S N b V) (hW : MatrixLists S' L c W) :
    MatrixLists (S * S') (4 * N * L) (b * c) fun p => V p * W p := fun α β => by
  have h := Listed.matrix_mul (U := Matrix.of fun i j p => V p i j)
    (V := Matrix.of fun i j p => W p i j) hV hW α β
  have he : (Matrix.of (fun i j p => V p i j) * Matrix.of fun i j p => W p i j) α β =
      fun p => (V p * W p) α β := by
    funext p
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply,Matrix.of_apply]
  rwa [he] at h

/-- Commutators of matrix functions. -/
theorem matrixLists_comm {V W : M → Mat} (hV : MatrixLists S N b V) (hW : MatrixLists S' L c W) :
    MatrixLists (S * S') (8 * N * L) (b * c) fun p => Connection.comm (V p) (W p) :=
    fun α β => by
  have h := Listed.matrix_comm (U := Matrix.of fun i j p => V p i j)
    (V := Matrix.of fun i j p => W p i j) hV hW α β
  have he : (Matrix.of (fun i j p => V p i j) * (Matrix.of fun i j p => W p i j) -
      (Matrix.of fun i j p => W p i j) * Matrix.of fun i j p => V p i j) α β =
      fun p => Connection.comm (V p) (W p) α β := by
    funext p
    simp only [Connection.comm,Matrix.sub_apply,Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply,
      Pi.sub_apply,Matrix.of_apply]
  rwa [he] at h

end Functions

section Derivatives

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {X : ∀ p : M, TangentSpace I p}
    {S S' : Set (M → ℝ)} {N : ℕ} {b : ℝ} {f : M → ℝ}

/-- Pointwise products of sets of smooth functions consist of smooth functions. -/
theorem smooth_mul_set (hS : ∀ u ∈ S, SmoothScalar I u) (hS' : ∀ u ∈ S', SmoothScalar I u) :
    ∀ u ∈ S * S', SmoothScalar I u := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact (hS u hu).mul (hS' v hv)

variable [IsManifold I 1 M]

/-- The set `X S = {X u : u ∈ S}` consists of smooth functions. -/
theorem smooth_action_set (hX : SmoothField I X) (hS : ∀ u ∈ S, SmoothScalar I u) :
    ∀ u ∈ D I X '' S, SmoothScalar I u := by
  rintro _ ⟨u,hu,rfl⟩
  exact (hS u hu).directional hX

/-- The derivative distributes over finite sums with constant coefficients. -/
theorem action_sum {ι : Type*} [Fintype ι] (l : ι → ℝ) {u : ι → M → ℝ}
    (hu : ∀ i, SmoothScalar I (u i)) :
    D I X (∑ i, l i • u i) = ∑ i, l i • D I X (u i) := by
  have he (v : ι → M → ℝ) : ∑ i, l i • v i = fun p => ∑ i, l i * v i p := by
    funext p
    rw [Finset.sum_apply]
    rfl
  rw [he,he]
  exact funext fun p => Connection.action_linear Finset.univ l hu p

/-- The derivative of a member of a class. -/
theorem lists_action (hS : ∀ u ∈ S, SmoothScalar I u) (h : f ∈ lists S N b) :
    D I X f ∈ lists (D I X '' S) N b :=
  Listed.image (fun _ c _ hu => action_sum c fun h => hS _ (hu h)) h fun _ hu =>
    mem_image_of_mem _ hu

/-- The derivative of a list of products. -/
theorem lists_action_mul (hS : ∀ u ∈ S, SmoothScalar I u) (hS' : ∀ u ∈ S', SmoothScalar I u)
    (h : f ∈ lists (S * S') N b) :
    D I X f ∈ lists (D I X '' S * S' ∪ S * D I X '' S') (2 * N) b :=
  Listed.leibniz (fun _ c _ hu => action_sum c fun h => smooth_mul_set hS hS' _ (hu h))
    (fun p hp r hr => funext fun q => Connection.action_mul (hS p hp) (hS' r hr) q) h

/-- **Lemma** `st:fd171-1:list-operations`. The classes `𝓛_{N,b}(𝓔)` of sets of smooth functions
are stable under finite linear combinations, products and derivatives along a smooth vector field,
with the stated lengths, bounds and generators, and larger data preserve membership. -/
theorem list_operations {ι : Type*} [Fintype ι] (hX : SmoothField I X)
    {N : ι → ℕ} {β : ι → ℝ} {𝓔 : ι → Set (M → ℝ)} {F : ι → M → ℝ} (l : ι → ℝ)
    (h𝓔 : ∀ i, ∀ u ∈ 𝓔 i, SmoothScalar I u) {K L : ℕ} {b c : ℝ} {S S' : Set (M → ℝ)}
    (hS : ∀ u ∈ S, SmoothScalar I u) (hS' : ∀ u ∈ S', SmoothScalar I u) :
    ((∀ i, F i ∈ lists (𝓔 i) (N i) (β i)) → (∀ i, |l i| * β i ≤ b) →
      (fun p => ∑ i, l i * F i p) ∈ lists (⋃ i, 𝓔 i) (∑ i, N i) b ∧
        ∀ p, D I X (fun q => ∑ i, l i * F i q) p = ∑ i, l i * D I X (F i) p) ∧
    (∀ f g, f ∈ lists S K b → g ∈ lists S' L c →
      (fun p => f p * g p) ∈ lists (S * S') (K * L) (b * c)) ∧
    (∀ f, f ∈ lists S K b → D I X f ∈ lists (D I X '' S) K b) ∧
    (∀ f, f ∈ lists (S * S') K b →
      D I X f ∈ lists (D I X '' S * S' ∪ S * D I X '' S') (2 * K) b) ∧
    (∀ (S₁ : Set (M → ℝ)) (K₁ : ℕ) (b₁ : ℝ), S ⊆ S₁ → K ≤ K₁ → b ≤ b₁ →
      lists S K b ⊆ lists S₁ K₁ b₁) ∧
    (∀ V W : M → Mat, MatrixLists S K b V → MatrixLists S' L c W →
      MatrixLists (S * S') (4 * K * L) (b * c) (fun p => V p * W p) ∧
      MatrixLists (S * S') (8 * K * L) (b * c) fun p => V p * W p - W p * V p) ∧
    (∀ u ∈ D I X '' S * S' ∪ S * D I X '' S', SmoothScalar I u) ∧
    ∀ f, f ∈ lists S K b → SmoothScalar I f ∧ SmoothScalar I (D I X f) := by
  refine ⟨fun h hb => ⟨lists_linear l h hb,fun p => Connection.action_linear _ l
      (fun i => lists_smooth (h𝓔 i) (h i)) p⟩,fun _ _ => lists_mul,fun _ => lists_action hS,
    fun _ => lists_action_mul hS hS',fun _ _ _ => lists_mono,
    fun _ _ hV hW => ⟨matrixLists_mul hV hW,matrixLists_comm hV hW⟩,?_,fun _ hf => ?_⟩
  · rintro u (hu | hu)
    · exact smooth_mul_set (smooth_action_set hX hS) hS' u hu
    · exact smooth_mul_set hS (smooth_action_set hX hS') u hu
  · exact ⟨lists_smooth hS hf,(lists_smooth hS hf).directional hX⟩

end Derivatives

end Curvature.Recovery
