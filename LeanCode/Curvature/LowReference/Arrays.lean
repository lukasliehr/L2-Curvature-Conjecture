import Curvature.LowReference.Global

/-!
# Scalar entries of arrays in the path classes

Tools for `st:fd180-8:connection`, `st:fd180-8:potential` and `st:fd180-8:words`. A field with
values in a finite dimensional Euclidean space belongs to one of the classes exactly when its
coordinates in a fixed basis do. This is applied to square sum arrays and to 4-by-4 matrices with
the Frobenius norm. Products and finite sums of scalar fields follow the rules of the classes.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {s b : ℝ}

/-! ### Products of scalar fields -/

section Scalar

variable {u v : ChartPoint → ℝ}

theorem ClassC.mul (hu : ClassC s b u) (hv : ClassC s b v) : ClassC s b fun z => u z * v z :=
  ClassC.apply₂ (ContinuousLinearMap.mul ℝ ℝ) hu hv

theorem ClassH.mul (hu : ClassC s b u) (hv : ClassH s b v) : ClassH s b fun z => u z * v z :=
  ClassH.apply₂ (ContinuousLinearMap.mul ℝ ℝ) hu hv

theorem ClassB.mul (hu : ClassB s b u) (hv : ClassB s b v) : ClassB s b fun z => u z * v z :=
  ClassB.apply₂ (ContinuousLinearMap.mul ℝ ℝ) hu hv

theorem ClassN.mul (hu : ClassB s b u) (hv : ClassN s b v) : ClassN s b fun z => u z * v z :=
  ClassN.apply₂ (ContinuousLinearMap.mul ℝ ℝ) hu hv

end Scalar

/-! ### Differences, sums and coordinates -/

section Linear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {f g : ChartPoint → V}

theorem ClassH.neg (hf : ClassH s b f) : ClassH s b fun z => -f z :=
  hf.linear (-ContinuousLinearMap.id ℝ V)

theorem ClassB.neg (hf : ClassB s b f) : ClassB s b fun z => -f z :=
  hf.linear (-ContinuousLinearMap.id ℝ V)

theorem ClassN.neg (hf : ClassN s b f) : ClassN s b fun z => -f z :=
  hf.linear (-ContinuousLinearMap.id ℝ V)

theorem ClassH.sub (hf : ClassH s b f) (hg : ClassH s b g) : ClassH s b fun z => f z - g z :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem ClassB.sub (hf : ClassB s b f) (hg : ClassB s b g) : ClassB s b fun z => f z - g z :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem ClassN.sub (hf : ClassN s b f) (hg : ClassN s b g) : ClassN s b fun z => f z - g z :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem ClassH.zero : ClassH s b fun _ => (0:V) :=
  (ClassH.sum (∅ : Finset ℕ) (u := fun _ _ => (0:V)) (by simp)).congr fun _ _ => by simp

theorem ClassN.zero : ClassN s b fun _ => (0:V) := ⟨ClassB.const 0, fun _ _ => MemLp.zero⟩

theorem ClassB.sum {ι : Type*} (S : Finset ι) {u : ι → ChartPoint → V}
    (h : ∀ i ∈ S, ClassB s b (u i)) : ClassB s b fun z => ∑ i ∈ S, u i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ClassB.const (s := s) (b := b) (0:V)
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ClassN.sum {ι : Type*} (S : Finset ι) {u : ι → ChartPoint → V}
    (h : ∀ i ∈ S, ClassN s b (u i)) : ClassN s b fun z => ∑ i ∈ S, u i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ClassN.zero (s := s) (b := b) (V := V)
  | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {ι : Type*} [Fintype ι] (E : Basis ι ℝ V)

theorem ClassH.basis_iff : ClassH s b f ↔ ∀ i, ClassH s b fun z => E.repr (f z) i := by
  refine ⟨fun h i => h.linear (LinearMap.toContinuousLinearMap (E.coord i)), fun h => ?_⟩
  exact (ClassH.sum Finset.univ fun i _ =>
    (h i).linear (ContinuousLinearMap.toSpanSingleton ℝ (E i))).congr
      fun z _ => (E.sum_repr (f z)).symm

theorem ClassB.basis_iff : ClassB s b f ↔ ∀ i, ClassB s b fun z => E.repr (f z) i := by
  refine ⟨fun h i => h.linear (LinearMap.toContinuousLinearMap (E.coord i)), fun h => ?_⟩
  exact (ClassB.sum Finset.univ fun i _ =>
    (h i).linear (ContinuousLinearMap.toSpanSingleton ℝ (E i))).congr
      fun z _ => (E.sum_repr (f z)).symm

theorem ClassN.basis_iff : ClassN s b f ↔ ∀ i, ClassN s b fun z => E.repr (f z) i := by
  refine ⟨fun h i => h.linear (LinearMap.toContinuousLinearMap (E.coord i)), fun h => ?_⟩
  exact (ClassN.sum Finset.univ fun i _ =>
    (h i).linear (ContinuousLinearMap.toSpanSingleton ℝ (E i))).congr
      fun z _ => (E.sum_repr (f z)).symm

end Linear

/-! ### Square sum arrays -/

section Arrays

variable {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}

/-- The array with the entries `U i` in the Euclidean space of the square sum norm. -/
def arrayField (U : ι → ChartPoint → ℝ) (z : ChartPoint) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => U i z

omit [Fintype ι] in
theorem arrayField_apply (z : ChartPoint) (i : ι) : arrayField U z i = U i z := rfl

theorem ClassH.array_iff : ClassH s b (arrayField U) ↔ ∀ i, ClassH s b (U i) := by
  classical
  exact ClassH.basis_iff (EuclideanSpace.basisFun ι ℝ).toBasis

theorem ClassB.array_iff : ClassB s b (arrayField U) ↔ ∀ i, ClassB s b (U i) := by
  classical
  exact ClassB.basis_iff (EuclideanSpace.basisFun ι ℝ).toBasis

theorem ClassN.array_iff : ClassN s b (arrayField U) ↔ ∀ i, ClassN s b (U i) := by
  classical
  exact ClassN.basis_iff (EuclideanSpace.basisFun ι ℝ).toBasis

end Arrays

/-! ### Matrices with the Frobenius norm -/

section Matrices

open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {M : ChartPoint → Matrix (Fin d) (Fin d) ℝ}

attribute [local instance] Harmonic.InteriorHessian.frobeniusInner

theorem ClassH.matrix_iff : ClassH s b M ↔ ∀ i j, ClassH s b fun z => M z i j :=
  (ClassH.basis_iff (Matrix.stdBasis ℝ (Fin d) (Fin d))).trans
    ⟨fun h i j => h (i,j), fun h i => h i.1 i.2⟩

theorem ClassB.matrix_iff : ClassB s b M ↔ ∀ i j, ClassB s b fun z => M z i j :=
  (ClassB.basis_iff (Matrix.stdBasis ℝ (Fin d) (Fin d))).trans
    ⟨fun h i j => h (i,j), fun h i => h i.1 i.2⟩

theorem ClassN.matrix_iff : ClassN s b M ↔ ∀ i j, ClassN s b fun z => M z i j :=
  (ClassN.basis_iff (Matrix.stdBasis ℝ (Fin d) (Fin d))).trans
    ⟨fun h i j => h (i,j), fun h i => h i.1 i.2⟩

end Matrices

end Curvature.LowReference
