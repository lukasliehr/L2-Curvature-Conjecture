import Curvature.Cartan.CurvatureSign
import Curvature.Cartan.Conventions.Weyl

/-!
# Frame and curvature conventions for the Cartan wave equation

Definition 122.1 (`st:cartan-wave:conventions`). Spacetime operations
on real fields are those of Definition 38.1, including on both faces.
Represent a complex multilinear field by its two real parts. This
description applies to zero slots, and keeps the derivative slots
in the order outer then inner.
-/

open Module
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.Cartan
open Cap

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] [DecidableEq ι] {s : ℕ} {p : M}
    {g : BilinearField I M} (ha : HasChartExtensions I I (id : M → M))
    (hg : SmoothMetric I g) (b : Basis ι ℝ E)

abbrev ComplexField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (s : ℕ) := Ambient I M 0 s × Ambient I M 0 s

def asField (F : ∀ p : M, Form ℂ (TangentSpace I p) s) : ComplexField I M s :=
  ⟨fun p => letI := tangent_finite I p
            (Tensor.covariantEquiv _ s).symm (realPart (F p)),
   fun p => letI := tangent_finite I p
            (Tensor.covariantEquiv _ s).symm (imagPart (F p))⟩

def complexValue (F : ComplexField I M s) (p : M) (X : Fin s → TangentSpace I p) : ℂ :=
  letI := tangent_finite I p
  ↑(Tensor.covariantEquiv _ s (F.1 p) X) + ↑(Tensor.covariantEquiv _ s (F.2 p) X) * Complex.I

theorem asField_apply (F : ∀ p : M, Form ℂ (TangentSpace I p) s)
    (X : Fin s → TangentSpace I p) :
    complexValue (asField F) p X = F p X := by
  letI := tangent_finite I p
  simp only [complexValue,asField,LinearEquiv.apply_symm_apply]
  exact Complex.re_add_im _

def ComplexSmoothOn (F : ComplexField I M s) (O : Set M) : Prop :=
  TensorSmoothOn I b F.1 O ∧ TensorSmoothOn I b F.2 O

def complexDerivative (g : BilinearField I M) (F : ComplexField I M s) : ComplexField I M (s+1) :=
  (localDerivative ha g b F.1,localDerivative ha g b F.2)

def complexWave (F : ComplexField I M s) : ComplexField I M s :=
  (wave ha hg b F.1,wave ha hg b F.2)

def complexCommutator (g : BilinearField I M) (F : ComplexField I M s)
    (p : M) (x y : TangentSpace I p) :=
  (commutator ha g b F.1 p x y, commutator ha g b F.2 p x y)

include hg in
theorem complexDerivative_smooth {F : ComplexField I M s} {O : Set M}
    (h : ComplexSmoothOn b F O) : ComplexSmoothOn b (complexDerivative ha b g F) O :=
  ⟨h.1.derivative ha hg,h.2.derivative ha hg⟩

end Curvature.Cartan
