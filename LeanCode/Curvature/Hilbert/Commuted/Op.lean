import Curvature.Tensor.WeightedContractions.Trace

/-!
# Bilinear metric contractions

For Lemmas 6.26 and 6.27 (`st:hilbert-b:commuted`,
`st:fm006-2:covariant-products`), this syntax is independent of
the manifold, metric and basis. The permutation takes old slot
numbers to their new positions.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor

inductive Op (r s : ℕ) : ℕ → Type
  | tensor : Op r s (r+s)
  | perm {t u : ℕ} (a : Op r s t) (e : Fin t ≃ Fin u) : Op r s u
  | trace {t : ℕ} (a : Op r s (t+1+1)) : Op r s t

namespace Op

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {r s t : ℕ}

def eval (L : V ≃ₗ[ℝ] Dual ℝ V) (P : Tensor V 0 r) (Q : Tensor V 0 s) :
    {t : ℕ} → Op r s t → Tensor V 0 t
  | _, .tensor => product P Q
  | _, .perm a e => WeightedContractions.permute e.symm (eval L P Q a)
  | _, .trace a => WeightedContractions.tracePair L (eval L P Q a)

end Op
end Curvature.Hilbert.Commuted
