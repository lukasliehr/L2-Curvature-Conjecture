import Curvature.Heat.Hermitian.Bundle
import Curvature.Geometry.Current.Tensorial

/-!
# Complex constants for a real connection

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). A Hermitian connection
acts on sections of the underlying smooth real bundle. Besides real
metric compatibility, it commutes with complex constants.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold
noncomputable section

namespace Curvature.Heat.Hermitian

attribute [local instance] InnerProductSpace.complexToReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    [FiberBundle A P]

def ComplexConnection (D : CovariantDerivative I A P) : Prop :=
  ∀ (c : ℂ) (s : ∀ x, P x),
    ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (s x)) →
    ∀ x v, D (c • s) x v = c • D s x v

end Curvature.Heat.Hermitian
