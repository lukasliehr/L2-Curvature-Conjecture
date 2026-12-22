import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Mul

/-!
# Operations on source classes

Lemma `st:fm040-1:class-operations`. The class of a family is its span over
a commutative coefficient ring acting on a commutative algebra. In a setting
the algebra consists of all real functions and the coefficients are either
the real constants or the Laurent polynomials in the lapse. All rules are
those of the product of submodules.
-/

open scoped Pointwise
noncomputable section

namespace Curvature.Connection.Classes

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B] {S S' : Set B} {u v : B}

theorem zero : (0 : B) ∈ Submodule.span K S := Submodule.zero_mem _

theorem add (hu : u ∈ Submodule.span K S) (hv : v ∈ Submodule.span K S) :
    u + v ∈ Submodule.span K S := Submodule.add_mem _ hu hv

theorem smul (b : K) (hu : u ∈ Submodule.span K S) : b • u ∈ Submodule.span K S :=
  Submodule.smul_mem _ b hu

theorem mono (h : S ⊆ S') : Submodule.span K S ≤ Submodule.span K S' := Submodule.span_mono h

/-- The class of a union consists of the sums of one member of each class. -/
theorem union : (Submodule.span K (S ∪ S') : Set B) =
    {x | ∃ u ∈ Submodule.span K S, ∃ v ∈ Submodule.span K S', u + v = x} := by
  ext x
  rw [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup]
  rfl

theorem mul (hu : u ∈ Submodule.span K S) (hv : v ∈ Submodule.span K S') :
    u * v ∈ Submodule.span K (S * S') := by
  rw [← Submodule.span_mul_span]
  exact Submodule.mul_mem_mul hu hv

theorem le (h : ∀ u ∈ S, u ∈ Submodule.span K S') :
    Submodule.span K S ≤ Submodule.span K S' := Submodule.span_le.mpr h

/-- Entries of a product of rectangular matrices with a finite middle index. -/
theorem matrix_mul {I J L : Type*} [Fintype J] {U : Matrix I J B} {V : Matrix J L B}
    (hU : ∀ i j, U i j ∈ Submodule.span K S) (hV : ∀ j l, V j l ∈ Submodule.span K S')
    (i : I) (l : L) : (U * V) i l ∈ Submodule.span K (S * S') := by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun j _ => mul (hU i j) (hV j l)

/-- Entries of the commutator of two square matrices. -/
theorem matrix_lie {I : Type*} [Fintype I] {U V : Matrix I I B}
    (hU : ∀ i j, U i j ∈ Submodule.span K S) (hV : ∀ i j, V i j ∈ Submodule.span K S')
    (i j : I) : (U * V - V * U) i j ∈ Submodule.span K (S * S') := by
  rw [Matrix.sub_apply]
  refine Submodule.sub_mem _ (matrix_mul hU hV i j) ?_
  rw [mul_comm S S']
  exact matrix_mul hV hU i j

end Curvature.Connection.Classes
