import Curvature.Geometry.Current.Tensorial
import Curvature.Geometry.Current.Tangent

/-!
# Covariant tensors taking values in a vector bundle

Definition 8.7. Smoothness is tested by evaluation on local vector
fields, and the empty tuple identifies order zero with the bundle.
The input connection is mathlib's covariant derivative. A new
covariant direction is placed before all the old ones.

See `st:sequence:bundle-setting`.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

abbrev Form (E V : Type*) [AddCommMonoid E] [Module ℝ E] [AddCommMonoid V] [Module ℝ V]
    (i : ℕ) := MultilinearMap ℝ (fun _ : Fin i => E) V

abbrev Field (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (V : M → Type*) [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℝ (V p)] (i : ℕ) :=
  ∀ p : M, Form (TangentSpace 𝓘(ℝ,E) p) (V p) i

abbrev Vector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] := ∀ p : M, TangentSpace 𝓘(ℝ,E) p

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
local notation "I" => 𝓘(ℝ,E)
variable {i : ℕ} {p : M} {O : Set M} {g : BilinearField 𝓘(ℝ,E) M}
    {D : CovariantDerivative 𝓘(ℝ,E) A V}

def eval (U : Field E V i) (Y : Fin i → Vector E M) (p : M) : V p :=
  U p (fun j => Y j p)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

def Regular (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace (TotalSpace A V)] [FiberBundle A V] [VectorBundle ℝ A V]
    (k : ℕ∞ω) (O : Set M) (U : Field E V i) : Prop :=
  ∀ W ⊆ O, IsOpen W → ∀ Y : Fin i → Vector E M,
    (∀ j, ContMDiffOn I (I).tangent k (T% (Y j)) W) →
      ContMDiffOn I ((I).prod 𝓘(ℝ,A)) k (fun p => TotalSpace.mk' A p (eval U Y p)) W

def scalar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (u : ∀ p, V p) : Field E V 0 :=
  fun p => MultilinearMap.constOfIsEmpty ℝ _ (u p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem scalar_apply (u : ∀ p, V p) (p : M) (v : Fin 0 → TangentSpace I p) :
    scalar E u p v = u p := rfl

theorem regular_scalar {u : ∀ p, V p} {k : ℕ∞ω} (ho : IsOpen O) :
    Regular A k O (scalar E u) ↔ ContMDiffOn I ((I).prod 𝓘(ℝ,A)) k (T% u) O := by
  constructor
  · intro h
    exact h _ Subset.rfl ho (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  · intro h W hw _ _ _
    exact h.mono hw

variable [FiniteDimensional ℝ E]

def rate (hg : SmoothMetric I g) (D : CovariantDerivative I A V)
    (U : Field E V i) (p : M) (u : TangentSpace I p) (Y : Fin i → Vector E M) : V p :=
  D (eval U Y) p u -
    ∑ j : Fin i, U p (Function.update (fun k => Y k p) j (hg.vectorDerivative (Y j) p u))

end Curvature.Sequence.Bundle
