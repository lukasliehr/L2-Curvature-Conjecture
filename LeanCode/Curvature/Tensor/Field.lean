import Curvature.Geometry.Atlas
import Curvature.Tensor.Components

/-!
# Mixed tensor fields on smooth manifolds

For the identity models in Definition 10.11 we use the full maximal atlas.
The coordinate variable lies in the open chart target. On a field domain
`U`, only points whose chart inverse belongs to `U` enter the regularity test.
-/

open Filter Module Set IsManifold
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Tensor

/-- The manifold hypotheses of Definition 10.11, with the dimension supplied
by the model. Carrier universes are independent of the model universe. -/
abbrev Manifold (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧ IsManifold 𝓘(ℝ, E) ∞ M

/-- Tensor values over the actual tangent spaces of the carrier. -/
abbrev Field (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type*)
    [TopologicalSpace M] [ChartedSpace E M] (r s : ℕ) :=
  ∀ p : M, Tensor (TangentSpace 𝓘(ℝ, E) p) r s

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype ι] [DecidableEq ι]
  {χ ξ : OpenPartialHomeomorph M E} {r s : ℕ} {p : M}

open Curvature.Atlas

theorem dual_coordinateBasis (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hp : p ∈ χ.source) (b : Basis ι ℝ E) (i : ι) :
    (coordinateBasis hχ hp b).dualBasis i =
      (b.dualBasis i).comp (differential hχ hp).toLinearEquiv.toLinearMap := by
  apply (coordinateBasis hχ hp b).ext
  intro j
  rw [Module.Basis.dualBasis_apply_self, LinearMap.comp_apply, coordinateBasis_apply]
  change _ = b.dualBasis i (differential hχ hp ((differential hχ hp).symm (b j)))
  rw [ContinuousLinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply_self]

/-- The abstract change of basis is the Jacobian of the coordinate transition. -/
theorem transition_derivative (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (hξ : ξ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp' : p ∈ ξ.source) (a i : ι) :
    transition (coordinateBasis hχ hp b) (coordinateBasis hξ hp' b) a i =
      b.dualBasis a (fderiv ℝ (ξ ∘ χ.symm) (χ p) (b i)) := by
  rw [Tensor.transition_apply, dual_coordinateBasis, Atlas.transition_apply hχ hp hξ hp']
  rfl

/-- Components in a fixed chart, represented by a total function on the
model space. The values outside the target play no role. -/
def inChart (b : Basis ι ℝ E) (χ : OpenPartialHomeomorph M E) (F : Field E M r s)
    (I : Fin r → ι) (J : Fin s → ι) (x : E) : ℝ :=
  evaluate
    (fun i => (b.dualBasis (I i)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ (χ.symm x)).toLinearMap)
    (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm x (b (J j))) (F (χ.symm x))

theorem inChart_apply (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hp : p ∈ χ.source) (F : Field E M r s) (I : Fin r → ι) (J : Fin s → ι) :
    inChart b χ F I J (χ p) = components (coordinateBasis hχ hp b) r s (F p) (I, J) := by
  unfold inChart
  rw [χ.left_inv hp, components_eq_evaluate]
  simp only [Function.comp_def, dual_coordinateBasis]
  rfl

/-- The componentwise regularity test for any finite order or smoothness. -/
def RegularOn (b : Basis ι ℝ E) (k : ℕ∞ω) (F : Field E M r s) (U : Set M) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M, ∀ I J, ContDiffOn ℝ k (inChart b χ F I J)
    (χ.target ∩ χ.symm ⁻¹' U)

variable {U : Set M} {b : Basis ι ℝ E} {k : ℕ∞ω}

theorem RegularOn.congr {F G : Field E M r s} (h : RegularOn b k F U)
    (he : ∀ p ∈ U, F p = G p) : RegularOn b k G U := by
  intro χ hχ I J
  refine (h χ hχ I J).congr ?_
  intro x hx
  unfold inChart
  rw [he _ hx.2]

/-- The contraction computed in any chart equals the contraction defined
on the tangent fibre. No derivative of the choice of chart is involved. -/
theorem contract_inChart (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (F : Field E M (r + 1) (s + 1)) (i : Fin (r + 1)) (j : Fin (s + 1))
    (I : Fin r → ι) (J : Fin s → ι) {x : E} (hx : x ∈ χ.target) :
    inChart b χ (fun p => contract i j (F p)) I J x =
      ∑ a, inChart b χ F (i.insertNth (α := fun _ => ι) a I)
        (j.insertNth (α := fun _ => ι) a J) x := by
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx
  simp only [inChart_apply b hχ hp, contract_components]

theorem RegularOn.contract {F : Field E M (r + 1) (s + 1)} (h : RegularOn b k F U)
    (i : Fin (r + 1)) (j : Fin (s + 1)) :
    RegularOn b k (fun p => Tensor.contract i j (F p)) U := by
  intro χ hχ I J
  apply ContDiffOn.congr (ContDiffOn.sum (s := Finset.univ) fun a _ =>
    h χ hχ (i.insertNth (α := fun _ => ι) a I) (j.insertNth (α := fun _ => ι) a J))
  exact fun _ hx => contract_inChart b hχ F i j I J hx.1

theorem RegularOn.product {r' s' : ℕ} {F : Field E M r s} {G : Field E M r' s'}
    (hF : RegularOn b k F U) (hG : RegularOn b k G U) :
    RegularOn b k (fun p => Tensor.product (F p) (G p)) U := by
  intro χ hχ A B
  obtain ⟨⟨I, I'⟩, rfl⟩ := (Fin.appendEquiv r r').surjective A
  obtain ⟨⟨J, J'⟩, rfl⟩ := (Fin.appendEquiv s s').surjective B
  refine ((hF χ hχ I J).mul (hG χ hχ I' J')).congr ?_
  intro x hx
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hx.1
  simp only [inChart_apply b hχ hp]
  exact product_components _ _ _ I I' J J'

/-- The basis and dual basis transition of 10.11 with the two coordinate
Jacobians evaluated at the same point. -/
theorem coordinate_transition (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (hξ : ξ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp' : p ∈ ξ.source) (i a : ι) :
    let B := fun a i => b.dualBasis a (fderiv ℝ (ξ ∘ χ.symm) (χ p) (b i))
    coordinateBasis hχ hp b i = ∑ j, B j i • coordinateBasis hξ hp' b j ∧
    (coordinateBasis hξ hp' b).dualBasis a =
      ∑ j, B a j • (coordinateBasis hχ hp b).dualBasis j := by
  dsimp only
  simp_rw [← transition_derivative b hχ hp hξ hp']
  exact ⟨vector_transition _ _ i, dual_transition _ _ a⟩

/-- The entire mixed Jacobian rule in actual charts. -/
theorem inChart_transition (b : Basis ι ℝ E) (F : Field E M r s)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (hξ : ξ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp' : p ∈ ξ.source)
    (A : Fin r → ι) (B : Fin s → ι) :
    inChart b ξ F A B (ξ p) =
      ∑ I : Fin r → ι, ∑ J : Fin s → ι,
        (∏ i, b.dualBasis (A i) (fderiv ℝ (ξ ∘ χ.symm) (χ p) (b (I i)))) *
        (∏ j, b.dualBasis (J j) (fderiv ℝ (χ ∘ ξ.symm) (ξ p) (b (B j)))) *
          inChart b χ F I J (χ p) := by
  simp only [inChart_apply b hχ hp, inChart_apply b hξ hp',
    ← transition_derivative b hχ hp hξ hp', ← transition_derivative b hξ hp' hχ hp]
  exact components_transition _ _ _ A B

end Curvature.Tensor
