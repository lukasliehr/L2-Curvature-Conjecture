import Curvature.Recovery.CapProducts.Definition

/-!
# Differentiating and summing component products

Lemma `st:fd177-1:component-products`. On a cap an ordered word is distributed over a product by
the allocations of its letters to the factors, where each subword keeps its order. The norm of an
array of linear combinations is at most the sum of the absolute coefficients times the norms. All
differentiated words of length `p` of a representation by products of `l` factors have a
representation by the products with these subwords, and the budget grows by `3^p l^p`. The rule for
the time derivative of a product holds at every point of the slab, also at the caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (Setting)
open Connection.Words (composite ordered_products part part_length part_sublist)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)

section Frame

variable {E K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] (J : ModelWithCorners ℝ E K)
  (e : Fin 3 → ∀ p : N, TangentSpace J p) {κ : Type*} {l : ℕ}

/-- The products of `l` functions, for the lists of factors in `T`. -/
def termProducts (T : Set (Fin l → N → ℝ)) : Set (N → ℝ) := (fun u x => ∏ a, u a x) '' T

/-- The products in which the letters of a word of length `p` are distributed over the factors. -/
def distributed (T : Set (Fin l → N → ℝ)) (p : ℕ) : Set (N → ℝ) :=
  {F | ∃ u ∈ T, ∃ (W : List (Fin 3)) (σ : Fin W.length → Fin l), W.length = p ∧
    F = fun x => ∏ a, composite J e (part W σ a) (u a) x}

variable {J e} [IsManifold J ∞ N] (he : ∀ i, SmoothField J (e i))
include he

/-- All differentiated words of length `p` of an array represented by products of `l` factors. -/
theorem represented_distributed [Fintype κ] {T : Set (Fin l → N → ℝ)}
    (hT : ∀ u ∈ T, ∀ a, SmoothScalar J (u a)) {k : ℝ} {G : N → κ → ℝ}
    (h : Represented (termProducts T) k G) (p : ℕ) :
    Represented (distributed J e T p) (3 ^ p * l ^ p * k) (frameJet J e p G) := by
  refine h.jets he ?_ p (by positivity) ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact prod_smooth _ (hT u hu)
  · rintro _ ⟨u,hu,rfl⟩ W rfl
    have hd : composite J e W (fun x => ∏ a, u a x) = ∑ σ : Fin W.length → Fin l,
        (1:ℝ) • fun x => ∏ a, composite J e (part W σ a) (u a) x := by
      funext x
      rw [ordered_products he W u (hT u hu) x,Finset.sum_apply]
      exact Finset.sum_congr rfl fun σ _ => (one_mul _).symm
    have hc := Combo.of_fintype (S := distributed J e T W.length) (K := (l:ℝ) ^ W.length)
      (fun _ : Fin W.length → Fin l => (1:ℝ))
      (fun σ x => ∏ a, composite J e (part W σ a) (u a) x) (fun σ => ⟨u,hu,W,σ,rfl,rfl⟩) (by simp)
    exact hd ▸ hc

end Frame

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} (P : FramedProduct C 0 S Λ)

/-- On the Euclidean model an ordinary smooth function is its own extension. -/
theorem scalar_smooth {u : X → ℝ} (hu : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u) : SmoothScalar 𝓘(ℝ,X) u :=
  fun p a _ => ⟨u,univ,isOpen_univ,mem_univ _,(contMDiff_iff_contDiff.mp hu).contDiffOn,
    fun z _ _ => by simp⟩

theorem capFrame_smooth (s : P.J) (i : Fin 3) : SmoothField 𝓘(ℝ,X) (capFrame P s i) :=
  C.smooth_leafE (P.slab.level s) i

/-- **Lemma** `st:fd177-1:component-products`. Let `u₁,…,u_l` be smooth functions on a cap. A word
of length `p` applied to their product is the sum over the allocations `σ` of its letters, where
the letters given to one factor keep their order. An array of linear combinations of functions in
`L²` is bounded by the sum of the absolute coefficients times the norms. A representation by
products of `l` smooth factors gives one of all differentiated words of length `p`, with the
budget `3^p l^p N`. The product rule of `T` holds on the whole slab including both caps. -/
theorem component_products (s : P.J) :
    (∀ (l : ℕ) (u : Fin l → X → ℝ), (∀ a, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (u a)) →
      ∀ (W : List (Fin 3)) (x : X), composite 𝓘(ℝ,X) (capFrame P s) W (fun y => ∏ a, u a y) x =
        ∑ σ : Fin W.length → Fin l,
          ∏ a, composite 𝓘(ℝ,X) (capFrame P s) (part W σ a) (u a) x) ∧
    (∀ (W : List (Fin 3)) (l : ℕ) (σ : Fin W.length → Fin l),
      (∀ a, (part W σ a).Sublist W) ∧ ∑ a, (part W σ a).length = W.length) ∧
    (∀ {κ : Type*} [Fintype κ] {τ : κ → Type*} [∀ b, Fintype (τ b)] (c : ∀ b, τ b → ℝ)
      (u : ∀ b, τ b → X → ℝ), (∀ b v, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (u b v)) →
      (∀ b v, MemLp (u b v) 2 (P.slab.leaves.measure s)) →
      eLpNorm (fun x => arrayNorm fun b => ∑ v, c b v * u b v x) 2 (P.slab.leaves.measure s) ≤
        ∑ b, ∑ v, ENNReal.ofReal |c b v| * eLpNorm (u b v) 2 (P.slab.leaves.measure s)) ∧
    (∀ {κ : Type*} [Fintype κ] (l p : ℕ) (T : Set (Fin l → X → ℝ)) (N : ℝ) (G : X → κ → ℝ),
      (∀ u ∈ T, ∀ a, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (u a)) → Represented (termProducts T) N G →
      Represented (distributed 𝓘(ℝ,X) (capFrame P s) T p) (3 ^ p * l ^ p * N)
        (frameJet 𝓘(ℝ,X) (capFrame P s) p G)) ∧
    ∀ u v : M → ℝ, SmoothScalar I u → SmoothScalar I v → ∀ p,
      C.T (fun q => u q * v q) p = C.T u p * v p + u p * C.T v p :=
  ⟨fun _ u hu W x => ordered_products (capFrame_smooth P s) W u (fun a => scalar_smooth (hu a)) x,
    fun W _ σ => ⟨fun a => part_sublist W σ a,part_length W σ⟩,
    fun c _ hu _ => norm_combination (by norm_num) c fun b v =>
      (hu b v).continuous.aestronglyMeasurable,
    fun _ p _ _ _ hT h => represented_distributed (capFrame_smooth P s)
      (fun u hu a => scalar_smooth (hT u hu a)) h p,
    fun _ _ hu hv p => Connection.action_mul hu hv p⟩

end Curvature.Recovery.CapProducts
